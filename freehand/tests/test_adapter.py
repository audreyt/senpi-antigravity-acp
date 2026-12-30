# not Bend: exercise the actual FreeHand interpreter, process and loopback IO.
import concurrent.futures
import json
import os
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import patch
from freehand import session
from freehand.runtime.agent import Cancelled
from freehand_agy import TABLE, Failure, decide
from freehand_agy.host import Host, Peer

ROOT = Path(__file__).resolve().parents[1]
FAKE = ROOT / 'tests/peer'


class Integration(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=ROOT)
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        env = patch.dict(os.environ, FREEHAND_HOME=str(self.cwd / 'home'), GEMINI_API_KEY='unused', GOOGLE_CLOUD_PROJECT='unused')
        env.start()
        self.addCleanup(env.stop)

    def host(self, model='gemini-4-neon', timeout=6):
        path = session.create(self.cwd, interactive=False, overrides=dict(provider='agy', model=model, auth='none', reasoning_effort='high'))
        h = Host(path, lambda host: Peer(host, FAKE, timeout=timeout))
        self.addCleanup(h.close)
        return h

    def test_reuse_no_replay_and_external_edit(self):
        h = self.host('gemini-pro-orchestrator-neon')
        sid = h.message('first').split(':')[0]
        self.assertEqual(h.message('second'), sid+':2:1')
        h.path.write_text(h.path.read_text().replace('first', 'trimmed'))
        self.assertNotEqual(h.message('third').split(':')[0], sid)
        self.assertIsNone(h.a.meta['cost_usd'])

    def test_context_apply(self):
        h = self.host()
        self.assertTrue(h.message('edited').endswith('restored once'))
        self.assertEqual(len([i for i in h.a.items if i['role']=='tool']), 2)
        self.assertEqual(h.a.meta['turn'], 1)
        self.assertTrue(h.message('next').endswith(':2:1'))

    def test_once(self):
        with self.assertRaisesRegex(Failure, 'duplicate'):
            self.host().message('dup')
        self.assertEqual((self.cwd/'once').read_text(), 'test\n')

    def test_two_tools_one_prompt(self):
        h = self.host()
        self.assertIn('test\ntest', h.message('twice'))
        self.assertEqual(h.a.meta['bash_calls'], 2)
        self.assertTrue(h.message('next').endswith(':2:1'))

    def test_hook(self):
        h = self.host()
        h.a.pre_bash_hook = lambda cmd: 'testing refusal'
        self.assertIn('blocked by hook', h.message('tool'))
        self.assertFalse((self.cwd/'once').exists())

    def test_fail_closed(self):
        for text, reason in [('auth','expired'),('quota','quota'),('dead','stopped'),('context','too large'),
                             ('cancel','cancelled'),('native','permission'),('sibling','permission'),('unapproved','unapproved')]:
            with self.subTest(text=text):
                h = self.host()
                with self.assertRaisesRegex(Failure,reason) as cm:
                    h.message(text)
                self.assertNotIn('private-detail',str(cm.exception))
                self.assertIsNone(h.peer)
                self.assertEqual(h.a.meta['bash_calls'],0)

    def test_concurrent_cancel(self):
        a,b = self.host(), self.host()
        a.message('first')
        pgid = a.peer.proc.pid
        started = threading.Event()
        event = a.event
        def notify(kind, **data):
            event(kind, **data)
            if kind=='prompt': started.set()
        a.event = notify
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            pending = pool.submit(a.message,'hang')
            self.assertTrue(started.wait(2))
            reply = b.message('sibling alive')
            a.a.cancel()
            with self.assertRaises(Cancelled): pending.result(2)
            with self.assertRaises(ProcessLookupError): os.killpg(pgid,0)
            self.assertEqual(b.message('ok'), reply.replace(':1:1',':2:1'))

    def test_timeout(self):
        with self.assertRaisesRegex(Failure,'timed out'):
            self.host(timeout=0.5).message('hang')

    def test_cases(self):
        for item in json.loads((ROOT / 'core/cases.json').read_text()):
            expected = item['expected'] * 1024 if item['fn']=='cap' else item['expected']
            self.assertEqual(decide(item['fn'], *item['args']), expected)

    def test_caller_uses_table(self):
        h = self.host()
        with patch.dict(TABLE, merge=[2]*4), self.assertRaisesRegex(Failure, 'conflicting tool result'):
            h.message('tool')
        self.assertEqual((self.cwd/'once').read_text(), 'test\n')
        self.assertFalse(any(item['role']=='tool' for item in h.a.items))

    def test_substituted_arguments(self):
        with self.assertRaisesRegex(Failure, 'unapproved'):
            self.host().message('substitute')
        self.assertFalse((self.cwd/'once').exists())

    def test_cancel_while_parked(self):
        h = self.host()
        parked = threading.Event()
        pids = []
        original = h.a._wait_command
        def wait(proc, timeout):
            pids.extend([proc.pid, h.peer.proc.pid])
            parked.set()
            return original(proc, timeout)
        h.a._wait_command = wait
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            work = pool.submit(h.message, 'block')
            try:
                self.assertTrue(parked.wait(3))
                self.assertTrue(h.peer.parked)
            finally:
                h.a.cancel()
            with self.assertRaises(Cancelled): work.result(3)
        self.assertIsNone(h.peer)
        for pid in pids:
            with self.assertRaises(ProcessLookupError): os.killpg(pid, 0)

    def test_model_suffix_not_overridden(self):
        d = session.create(self.cwd, interactive=False, overrides=dict(provider='agy', model='gemini-4-neon-low',
                                                                   auth='none', reasoning_effort=None))
        h = Host(d, lambda host: Peer(host, FAKE, timeout=5))
        self.addCleanup(h.close)
        self.assertIsNone(h.a.cfg['reasoning_effort'])
        h.message('one')
        self.assertEqual(h.peer.expected['model'], 'gemini-4-neon')
        with self.assertRaisesRegex(Failure,'conflicting'):
            h.peer.configure('gemini-4-neon-low','high')

    def test_fork_and_restore(self):
        h = self.host()
        old = h.message('first').split(':')[0]
        d = session.fork(h.a.h)
        other = Host(d, lambda host: Peer(host, FAKE, timeout=5))
        self.addCleanup(other.close)
        new = other.message('second')
        self.assertNotEqual(new.split(':')[0], old)
        self.assertTrue(new.endswith(':1:5'))
        self.assertEqual(h.message('original'), old + ':2:1')

    def test_utf8_limit(self):
        h = self.host()
        h.message('first')
        with self.assertRaisesRegex(Failure, '1 MiB'): h.message('utf8')

    def test_malformed_edit_is_not_overwritten(self):
        h = self.host()
        h.message('first')
        h.path.write_text('{broken')
        with self.assertRaises(ValueError): h.message('second')
        self.assertEqual(h.path.read_text(), '{broken')

    def test_reject_model_drift(self):
        h = self.host()
        h.message('start')
        with self.assertRaisesRegex(Failure,'readback'):
            h.message('drift')

    def test_auxiliary_call_refused(self):
        with self.assertRaisesRegex(Failure, 'whole tasks'):
            self.host().a.provider.send(None, None, 'summary')

    # The original four decoder tests now traverse both pipes and the actual MCP server.
    def test_call_mcp_tool_matching_freehand_bash_bags_succeeds(self):
        self.assertIn('test', self.host().message('tool'))
        self.assertEqual((self.cwd/'once').read_text(), 'test\n')

    def test_conflicting_bags_fail(self):
        with self.assertRaisesRegex(Failure,'permission'): self.host().message('conflict')
        self.assertFalse((self.cwd/'once').exists())

    def test_wrong_server_fails(self):
        with self.assertRaisesRegex(Failure,'permission'): self.host().message('wrong_server')
        self.assertFalse((self.cwd/'once').exists())

    def test_execute_title_alone_fails(self):
        with self.assertRaisesRegex(Failure,'permission'): self.host().message('spoof')
        self.assertFalse((self.cwd/'once').exists())
