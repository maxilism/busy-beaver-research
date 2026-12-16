#!/bin/sh
# Compile sources afresh; imports outside this bundle use Lean's library only.
set -eu
cd "$(dirname "$0")/proof"
version=$(lean --version)
printf '%s\n' "$version"
case "$version" in
    'Lean (version 4.36.0,'*) ;;
    *) echo 'Expected Lean 4.36.0 on PATH.' >&2; exit 1 ;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for m in Raw Growth Compose Machine Clock; do
    printf 'Checking %s.lean\n' "$m"
    lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
printf '%s\n' 'Verification passed.'
