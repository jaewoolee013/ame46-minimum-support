#!/usr/bin/env bash
set -euo pipefail
source tools/env.sh
"$LEAN" --version | cmp - bootstrap/logs/toolchain.txt
python3 -I tools/prepare.py --verify
if compgen -G 'work/build/*.olean' > /dev/null; then
    echo 'Use a clean tree for a full rebuild.' >&2
    exit 1
fi
python3 -I tools/schedule.py
bash tools/conclude.sh
