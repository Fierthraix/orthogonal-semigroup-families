#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=${POOL_ROOT:-/tmp/lean-josh-ueD5ui}
export ELAN_HOME="$root/elan" LEAN_NUM_THREADS=2 LC_ALL=C.UTF-8
exe=${ALGEBRA_LEAN_BIN:-"$root/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
deps=${ALGEBRA_LEAN_PATH:-$(cat "$root/leanpath")}
build=$(mktemp -d "$PWD/build.XXXXXX")
export LEAN_PATH="$build:$deps"
runcheck () { timeout 150 "$exe" -j2 -DwarningAsError=true "$@"; }
runcheck --version
while IFS= read -r f; do
    echo "Checking $f"
    runcheck -o "$build/$f.olean" "$f.lean" < /dev/null
done <Modules.txt
runcheck Audit.lean | tee "$build/audit.txt"
python3 audit.py "$build/audit.txt"
