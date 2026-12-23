#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD/work/build:$PWD/tools:$LEAN_PATH"
cd tools
"$LEAN" -j1 -DwarningAsError=true -o External42.olean External42.lean
"$LEAN" -j1 -DwarningAsError=true Finish42.lean | tee ../audit/finish.log
cmp ../audit/finish.log ../reference/expected.log
