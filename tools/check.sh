#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
python3 -I tools/prepare.py --verify
python3 -I tools/coverage.py
cmp reference/roots.tsv audit/roots.tsv
python3 -I tools/witness.py
g++ -std=c++17 -O2 tools/verify.cpp -o audit/verify
audit/verify work/certs/*.txt
python3 -B proof/witness.py
python3 -B proof/short.py
python3 -B proof/check.py tables
