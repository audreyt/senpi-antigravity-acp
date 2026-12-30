Use `vp install --ignore-scripts --frozen-lockfile` here before the CLI smoke test.
The fixture pins the unpatched official Senpi host. A patched omo may supply its own
`antigravity-acp` provider even under `--no-extensions` and shadow the test target.
