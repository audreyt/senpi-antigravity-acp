#!/bin/bash
# not Bend: optional macOS Finder launcher for the terminal client, not a patch to the signed app.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$HOME"
exec "$here/freehand-agy" --enable
