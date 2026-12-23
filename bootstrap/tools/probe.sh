#!/bin/bash
set -euo pipefail
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
root="$PWD"
ln -s "$(realpath "${1:-run}")" "$w/run"
cd "$w"
source "$root/env.sh"
test -x run/lean/bin/lean
cmp "$root/mathlib-lake-manifest.json" run/math/lake-manifest.json
lean --version |cmp - "$root/logs/toolchain.txt"
sed 's/^/import /' "$root/tools/imports.txt" > Probe.lean
echo 'example : (2 : ℕ) + 2 = 4 := by decide +kernel' >>Probe.lean
ulimit -v 4194304
timeout 600 lean -j1 -DwarningAsError=true Probe.lean
echo 'Toolchain, manifest and all 9 direct Mathlib imports OK'
