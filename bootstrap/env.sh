base="$PWD"
export PATH="$base/run/lean/bin:$base/run:$PATH"
export LEAN_PATH="$base/src:$base/run/extra:$base/run/math/.lake/build/lib/lean"
export LEAN_SRC_PATH="$base/run/math"
for d in "$base"/run/math/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
  export LEAN_SRC_PATH="$LEAN_SRC_PATH:$d"
done
export LEAN_NUM_THREADS=2
export MATHLIB_CACHE_DIR="$base/run/cache"
