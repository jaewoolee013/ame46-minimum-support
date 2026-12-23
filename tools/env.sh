top="$(pwd)/deps"
export LEAN="$top/lean/bin/lean"
export LEAN_PATH="$top/math/.lake/build/lib/lean"
for x in "$top"/math/.lake/packages/*;do export LEAN_PATH=$LEAN_PATH:$x/.lake/build/lib/lean;done
export PATH="$top/lean/bin:$PATH" LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
unset LEAN_SYSROOT
