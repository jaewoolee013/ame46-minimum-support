#!/bin/bash
# Linux x86_64 only. Run from the unpacked L31 directory with an unused destination.
set -euo pipefail
unset PYTHONOPTIMIZE
root="$PWD"
mirror=
if [[ -n "${2-}" ]];then mirror=$(realpath "$2");fi
dest=$(realpath -m "${1:?supply new installation directory}")
test "$(uname -sm)" = 'Linux x86_64'
sha256sum --quiet -c src.sha256
mkdir "$dest"; cd "$dest"
mkdir lean math cache
fetch() {
  local name=$1 url=$2
  if [[ -n "$mirror" ]];then
    cp "$mirror/$name" "$name"
  else
    curl --fail --show-error --silent -L --retry 2 --max-time 240 "$url" -o "$name"
  fi
  local expected
  expected=$(awk -v n="$name" '$2==n {print $1}' "$root/tools/archives.sha256")
  test "${#expected}" = 64
  printf '%s  %s\n' "$expected" "$name"|sha256sum --quiet -c -
}
fetch lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst
tar --zstd -xf lean.tar.zst --strip-components=1 -C lean
lean/bin/lean --version | cmp - "$root/logs/toolchain.txt"
fetch math.tgz https://codeload.github.com/leanprover-community/mathlib4/tar.gz/refs/tags/v4.19.0
tar -xzf math.tgz --strip-components=1 -C math
cmp math/lake-manifest.json "$root/mathlib-lake-manifest.json"
python3 -B - <<'PY' >deps.txt
import json
for p in json.load(open('math/lake-manifest.json'))['packages']:
 assert p['url'].startswith('https://github.com/') and p['name'].isalnum()
 print(p['name'],p['url'].split('github.com/')[1],p['rev'])
PY
while read -r dep path rev; do
  fetch "$dep.tgz" "https://codeload.github.com/$path/tar.gz/$rev"
  mkdir -p "math/.lake/packages/$dep"
  tar -xzf "$dep.tgz" --strip-components=1 -C "math/.lake/packages/$dep"
done < deps.txt
fetch cache/leantar-0.1.15.tar.gz https://github.com/digama0/leangz/releases/download/v0.1.15/leantar-v0.1.15-x86_64-unknown-linux-musl.tar.gz
tar -xzOf cache/leantar-0.1.15.tar.gz --wildcards '*/leantar' >cache/leantar-0.1.15
sha256sum --quiet -c "$root/tools/archives.sha256"
chmod +x cache/leantar-0.1.15
# Only the cache client is locally adapted. No change to the math library.
if [[ -n "$mirror" ]];then cp "$mirror"/cache/*.ltar cache/;fi
cd math
top=$(realpath ..)
export PATH="$top/lean/bin:$top:$PATH" LEAN_PATH="$top/extra" LEAN_SRC_PATH=.
for x in .lake/packages/*;do export LEAN_SRC_PATH="$LEAN_SRC_PATH:$x";done
export MATHLIB_CACHE_DIR="$top/cache"
mkdir -p ../extra/Cache
cp Cache/*.lean ../extra/Cache/
sed -i '/^  getProofWidgets (← read).proofWidgetsBuildDir/d' ../extra/Cache/Requests.lean
cd ../extra
for m in Lean IO Hashing Requests;do lean -o Cache/$m.olean Cache/$m.lean;done
cd ../math
mapfile -t mods < "$root/tools/imports.txt"
lean --run ../extra/Cache/Main.lean get "${mods[@]}"
cd "$root"
bash tools/probe.sh "$dest"
(cd "$dest";sha256sum --quiet -c "$root/tools/oleans.sha256")
