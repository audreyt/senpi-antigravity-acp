# not Bend: bind FreeHand's file, lock, hook, command and journal APIs to ACP IO.
import base64
from pathlib import Path
import sys
import uuid

from freehand import hooks, session
from freehand.runtime import agent, imagefiles, providers
from . import Failure, decide
from .acp import Peer, wire


class Transcript(providers.Chat):
    name, api_base, api_key_env = 'agy', 'agy://local', None

    def send(self, *args, **kwargs):
        raise Failure('agy runs whole tasks only, not inference calls')


providers.PROVIDERS['agy'] = Transcript


def blocks(items):
    result = []
    for entry in items:
        parts = entry.get('content')
        if not isinstance(parts, list):
            result.append({'type': 'text', 'text': wire(entry).decode()})
            continue
        for p in parts:
            if p['type'] == 'text':
                result.append({'type': 'text', 'text': p['text']})
            elif p['type'] == 'image_url':
                value = providers._data_url(p['image_url']['url'])
                if not value or not value[0].startswith('image/'):
                    raise Failure('agy: only inline images are supported')
                base64.b64decode(value[1], validate=True)
                result.append({'type': 'image', 'data': value[1], 'mimeType': value[0]})
            else:
                raise Failure('agy: unsupported content block')
    return result


class Host:
    def __init__(self, directory, factory=Peer, verbose=False):
        self.a = a = agent.Agent(directory)
        self.verbose, self.factory, self.peer = verbose, factory, None
        self.scratch = a.state_dir
        self.path = a.h / 'transcript.json'
        self.guard = a._session_lock()
        self.guard.__enter__()
        try:
            if self.path.exists():
                self.validate(a._transcript_items(self.path.read_bytes()))
            a.start()
            if a.cfg.get('provider') != 'agy':
                raise Failure('not a FreeHand agy session')
            a.log_to_stderr = False
            a._interactive = False
            a.cfg['cache_keepalive_s'] = None
            # FreeHand fits an omitted effort to high. Read the un-fitted launch value instead.
            a.cfg["reasoning_effort"] = a.cfg["model_defaults"]["reasoning_effort"]
            a.meta.update(cost_known=False, cost_usd=None)
            self.cwd = Path(a.cfg['workdir'])
            hooks.attach(a, a.h, self.cwd)
            self.tools = {t['name']: dict(name=t['name'], description=t['description'], inputSchema=t['parameters'])
                          for t in a.tools if t['name'] == 'bash'}
            self.tools['context_apply'] = dict(name='context_apply', description=(
                'After editing transcript.json only: apply it now. End this turn immediately after this call. '
                'FreeHand automatically continues once in the edited context.'),
                inputSchema={'type': 'object', 'properties': {}, 'additionalProperties': False})
        except BaseException:
            self.close()
            raise

    def instructions(self):
        return (f'You are the Antigravity agent in FreeHand. The user works in {self.cwd}. '
                'Your only tools are MCP freehand: mcp_freehand_bash and mcp_freehand_context_apply. '
                'Use call_mcp_tool with ServerName="freehand", ToolName="bash", Arguments={"command":"..."} '
                'if tools are lazy. Never use native shell or files. The ACP cwd is private scratch. '
                f'Your editable context is {self.path}, JSON object with items in Chat format. '
                'Use host bash to read/edit it. Shorten or reorganize history; keep tool pairs together. '
                'Edits take effect after end_turn. For an immediate handoff after an edit call context_apply '
                'then end this turn; once per user message. Do not repeat completed tools.\n' +
                session.context_block(self.cwd, project=self.a.cfg.get('project_instructions', False), mcp_names=[]))

    def event(self, kind, **info):
        self.a.journal('agy_' + kind, **info)
        if self.verbose:
            print(kind, info, file=sys.stderr, flush=True)

    def close_peer(self):
        peer, self.peer = self.peer, None
        if peer:
            peer.close()

    def close(self):
        try:
            self.close_peer()
        finally:
            self.guard.__exit__(None, None, None)

    def check_cancel(self):
        self.a._check_cancel()

    @staticmethod
    def validate(items):
        results, calls = set(), set()
        for item in items:
            for call in item.get('tool_calls', []):
                if call['id'] in calls:
                    raise Failure('duplicate call ID in edited context')
                calls.add(call['id'])
            if item.get('role') == 'tool':
                key = item['tool_call_id']
                if key in results or key not in calls:
                    raise Failure('duplicate or unmatched result in edited context')
                results.add(key)
        if calls != results:
            raise Failure('unpaired call in edited context')

    def adopt(self):
        a = self.a
        if not self.path.exists() and not a.transcript_sha:
            return
        raw = self.path.read_bytes()
        if agent.sha(raw) != a.transcript_sha:
            self.validate(a._transcript_items(raw))
            a.load_transcript_if_edited(when='between turns')
            self.dirty = True
            self.event('edited', items=len(a.items))

    def save(self, *new):
        self.adopt()
        self.a.items.extend(new)
        self.a.save_transcript()
        self.a.save_meta()

    def assistant(self, text):
        self.reply.append(text)
        self.a.journal('assistant', text=text)
        self.save({'role': 'assistant', 'content': text})

    def tool(self, name, args):
        a = self.a
        self.adopt()
        cid = 'fh_' + uuid.uuid4().hex
        a.meta['tool_calls'] += 1
        encoded = wire(args).decode()
        call = {'role': 'assistant', 'content': '', 'tool_calls': [
            {'id': cid, 'type': 'function', 'function': {'name': name, 'arguments': encoded}}]}
        a.journal('tool_call', tool=name, args=encoded, call_id=cid)
        problem = agent.invalid_arguments(name, args)
        if problem:
            text = problem
        elif name == 'bash':
            text = a.tool_bash(args, a.meta['tool_calls'])
        elif name == 'context_apply' and not args:
            action = decide('boundary', True, self.dirty, True, self.used or self.requested)
            self.requested |= action == 2
            text = ('Accepted. End the turn now for automatic continuation.' if action == 2 else
                    'Not applied: no edit or continuation already used. Finish normally.')
            a.journal('tool_result', tool=name, result=text)
        else:
            raise Failure('FreeHand: unexpected tool or arguments')
        self.adopt()
        result = a.provider.tool_result(cid, text)
        matches = [item for item in a.items if item.get('tool_call_id') == cid]
        merge = decide('merge', bool(matches), not matches or matches == [result])
        if merge == 2:
            raise Failure('conflicting tool result')
        if merge == 1:
            self.save(call, result)
        self.event('tool', tool=name)
        return text

    def open(self):
        self.close_peer()
        self.peer = self.factory(self)
        self.peer.configure(self.a.cfg['model'], self.a.cfg.get('reasoning_effort'))
        self.event('opened')

    def message(self, text, images=()):
        a = self.a
        self.used = self.requested = self.dirty = False
        self.reply = []
        a.reset_cancel()
        try:
            self.adopt()
            if self.peer is None or decide('boundary', not self.peer.parked, self.dirty, False, False) == 1:
                self.open()
                self.seed = True
            a.meta['turn'] += 1
            a.meta['status'] = 'running'
            a.journal('user', text=text)
            if not a.items:
                session.set_title(a.h, ' '.join(text.split()[:9])[:90])
            self.save(a.provider.user([{'type': 'input_text', 'text': text}, *images]))
            while True:
                self.dirty = False
                data = imagefiles.outgoing(a, 'openai-chat')
                current = [] if self.used else [data[-1]]
                history = data if self.used else data[:-1]
                parts = []
                if self.seed and history:
                    parts = [{'type': 'text', 'text': 'Restored FreeHand context (history, not new requests):'},
                             *blocks(history), {'type': 'text', 'text': 'End of restored context.'}]
                if self.used:
                    parts.append({'type': 'text', 'text': 'Continue the pending user task after context_apply. Do not repeat completed actions.'})
                elif isinstance(current[0]['content'], str):
                    parts.append({'type': 'text', 'text': current[0]['content']})
                else:
                    parts.extend(blocks(current))
                self.seed = False
                a.edited_pending = False
                a._edit_tail.clear()
                self.peer.prompt(parts)
                self.adopt()
                action = decide('boundary', not self.peer.parked and not self.peer.active,
                                self.dirty, self.requested, self.used)
                if action == 3:
                    raise Failure('agy: unfinished tool at boundary')
                if action in (1, 2):
                    self.open()
                    self.seed = True
                if action != 2:
                    break
                self.used, self.requested = True, False
                self.reply.clear()
            if not self.reply:
                raise Failure('agy: ended without assistant text')
            answer = ''.join(self.reply)
            self.save()
            a.finish('done', answer)
            return answer
        except BaseException:
            self.close_peer()
            a.meta.update(status='error', finish_summary='Interrupted or failed; not retried')
            a.save_meta()
            raise
