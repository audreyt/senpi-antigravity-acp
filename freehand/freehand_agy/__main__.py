# not Bend: isolated CLI and foreground FreeHand session IO.
import argparse
import contextlib
import json
from pathlib import Path
import sys
import freehand

if freehand.__version__ != '0.2.1':
    sys.exit('freehand-agy needs FreeHand 0.2.1; review the adapter before upgrading')
from freehand import session
from . import Failure
from .host import Host, Peer


def main():
    p = argparse.ArgumentParser(prog='freehand-agy')
    p.add_argument('--enable', action='store_true', required=True, help='use signed-in agy for this session only')
    p.add_argument('--models', action='store_true')
    p.add_argument('--model')
    p.add_argument('--effort')
    p.add_argument('--verbose', action='store_true')
    p.add_argument('--resume')
    p.add_argument('--fork', action='store_true')
    p.add_argument('--rewind', type=int, metavar='KEEP_USERS')
    p.add_argument('-p', '--print', dest='task')
    opt = p.parse_args()
    if opt.resume:
        found = session.matching_sessions(opt.resume)
        if len(found) != 1 or json.loads((found[0] / 'config.json').read_bytes()).get('provider') != 'agy':
            p.error('need a unique agy session')
        d = found[0]
        if opt.rewind is not None:
            items = json.loads((d / 'transcript.json').read_bytes())['items']
            users = [i for i, it in enumerate(items) if it.get('role') == 'user']
            if not 0 <= opt.rewind < len(users):
                p.error('rewind needs an earlier user count')
            d = session.fork(d, items[:users[opt.rewind]], rewind_users=opt.rewind)
        elif opt.fork:
            d = session.fork(d)
    else:
        if opt.fork or opt.rewind is not None:
            p.error('fork/rewind need --resume')
        d = session.create(Path.cwd(), interactive=opt.task is None, overrides={
            'provider': 'agy', 'model': opt.model or 'gemini-4-neon', 'auth': 'none', 'api_key_env': None,
            'api_base': 'agy://local', 'reasoning_effort': opt.effort, 'context_window': None})
    print(f'FreeHand · agy · {d.name} · cost unknown', file=sys.stderr, flush=True)
    with contextlib.closing(Host(d, verbose=opt.verbose)) as host:
        if opt.models:
            host.peer = Peer(host)
            for choice in host.peer.options['model']['options']:
                print(choice['value'], choice.get('name', ''))
            return
        if opt.model:
            host.a.cfg['model'] = opt.model
        if opt.effort:
            host.a.cfg['reasoning_effort'] = opt.effort
        if opt.task is not None:
            text = sys.stdin.read() if opt.task == '-' else opt.task
            if not text.strip():
                p.error('empty task')
            print(host.message(text))
            return
        while True:
            try:
                text = input('freehand · agy > ')
            except EOFError:
                return
            if text == '/quit':
                return
            if text.strip():
                print(host.message(text))


if __name__ == '__main__':
    try:
        main()
    except Failure as e:
        sys.exit(str(e))
    except KeyboardInterrupt:
        sys.exit('agy: interrupted')
    except Exception as e:
        sys.exit('agy: local transport or transcript failure (' + type(e).__name__ + ')')
