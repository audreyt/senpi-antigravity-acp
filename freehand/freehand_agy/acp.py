# not Bend: FreeHand stdin/stdout and child process IO; ACP and MCP live in the common runtime.
import contextlib
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import tempfile
import time

from . import Failure, decide

FRAME = decide("cap", True)
AGY = Path.home() / '.local/bin/agy'
PROFILE = '''---
name: freehand
description: "FreeHand client, host tools only"
mainAgent: true
subagent: false
tools: []
inheritCustomizations: false
excludeDefaultComponents: true
commandExecutionPolicy: "off"
---
'''
RUNTIME = Path(__file__).with_name('agy-turn')


def wire(obj):
    return json.dumps(obj, ensure_ascii=False, allow_nan=False, separators=(',', ':')).encode()


class Peer:
    """Private pipe, one child group per FreeHand context. Never an inference endpoint."""
    def __init__(self, host, executable=AGY, timeout=600):
        self.host, self.timeout = host, timeout
        self.active = self.parked = False
        self.proc = None
        self.buf = b''
        self.stack = contextlib.ExitStack()
        try:
            self.root = Path(self.stack.enter_context(tempfile.TemporaryDirectory(dir=host.scratch)))
            folder = self.root / '.agents/agents/freehand'
            folder.mkdir(parents=True, mode=0o700)
            (folder / 'agent.md').write_text(PROFILE)
            if not os.access(executable, os.X_OK):
                raise Failure('agy: executable not installed in ~/.local/bin')
            if not os.access(RUNTIME, os.X_OK):
                raise Failure('FreeHand: missing runtime; run vp run build:freehand in senpi')
            self.io = self.stack.enter_context(selectors.DefaultSelector())
            # No ambient loader settings. Shared Bend environment filter runs again at agy spawn.
            env = {k: os.environ[k] for k in ('HOME', 'USER', 'LOGNAME', 'LANG', 'LC_ALL',
                   'XDG_RUNTIME_DIR', 'DBUS_SESSION_BUS_ADDRESS') if k in os.environ}
            env['PATH'] = '/usr/bin:/bin:/usr/sbin:/sbin'
            self.proc = subprocess.Popen([RUNTIME], cwd=self.root, env=env, stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                         start_new_session=True, bufsize=0)
            os.set_blocking(self.proc.stdin.fileno(), False)
            self.io.register(self.proc.stdout, selectors.EVENT_READ)
            self.limit = time.monotonic() + min(60, timeout)
            self.write('open', executable=str(executable), instructions=host.instructions(), tools=list(host.tools.values()))
            self.options = {o['id']: o for o in self.read('opened')['options']}
        except BaseException:
            self.close()
            raise

    def close(self):
        p, self.proc = self.proc, None
        try:
            if p is not None:
                if self.active:
                    with contextlib.suppress(OSError):
                        os.write(p.stdin.fileno(), b'{"kind":"cancel"}\n')
                self.active = False
                p.stdin.close()
                # Keep the group leader unreaped until the last signal: avoid PID reuse.
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(p.pid, signal.SIGKILL)
                p.stdout.close()
                p.wait(timeout=5)
        finally:
            self.stack.close()

    def configure(self, model, effort):
        self.write('configure', model=model, effort=effort)
        self.expected = self.read('configured')['expected']
        self.host.event('controls', **self.expected)

    def check(self):
        self.host.check_cancel()
        if time.monotonic() >= self.limit:
            raise Failure('agy: turn timed out')

    def write(self, kind, **fields):
        data = memoryview(wire(dict(kind=kind, **fields)) + b'\n')
        if len(data) > FRAME:
            raise Failure('agy: frame over 4 MiB; shorten context')
        with selectors.DefaultSelector() as ready:
            ready.register(self.proc.stdin, selectors.EVENT_WRITE)
            while data:
                self.check()
                if ready.select(0.2):
                    try:
                        data = data[os.write(self.proc.stdin.fileno(), data):]
                    except BrokenPipeError:
                        raise Failure('agy: runtime stopped accepting requests') from None

    def read(self, until):
        while True:
            self.check()
            if b'\n' not in self.buf:
                if len(self.buf) > FRAME:
                    raise Failure('agy: oversized runtime frame')
                if self.io.select(0.2):
                    data = os.read(self.proc.stdout.fileno(), 65536)
                    if not data:
                        raise Failure('agy: runtime stopped before replying')
                    self.buf += data
                continue
            line, self.buf = self.buf.split(b'\n', 1)
            msg = json.loads(line)
            kind = msg.pop('kind')
            if kind == until:
                return msg
            if kind == 'failure':
                raise Failure(msg['message'])
            if kind == 'usage':
                usage = {k: msg[k] for k in ('used', 'size') if type(msg.get(k)) is int}
                if 'used' in usage:
                    self.host.a.meta['last_context_tokens'] = usage['used']
                if 'size' in usage:
                    self.host.a.meta['agy_context_window'] = usage['size']
                self.host.event('usage', **usage)
            elif kind == 'permission':
                self.host.event('permission', tool=msg['tool'])
            elif kind == 'assistant' and self.active:
                self.host.assistant(msg['text'])
            elif kind == 'tool' and self.active:
                self.parked = True
                text = self.host.tool(msg['name'], msg['args'])
                self.write('result', id=msg['id'], text=text)
                self.parked = False
            else:
                raise Failure('agy: unexpected runtime event')

    def prompt(self, blocks):
        self.active = True
        self.limit = time.monotonic() + self.timeout
        self.host.event('prompt', bytes=len(wire(blocks)))
        self.write('prompt', blocks=blocks)
        result = self.read('done')
        self.active = False
        self.host.event('end_turn', updates=result['updates'])
