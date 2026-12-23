#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
if [ ! -d work/build ]; then
  python3 -I tools/prepare.py "${1:-AME46-data-v0.1.0.zip}"
else
  python3 -I tools/prepare.py --verify
fi
python3 -I tools/coverage.py
cmp reference/roots.tsv audit/roots.tsv
python3 -I tools/witness.py
python3 -B proof/witness.py
python3 -B proof/check.py tables
echo 'Quick checks passed. The full Lean build is separate.'
