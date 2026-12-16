#!/bin/sh
# maxilism | CC BY 4.0
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
PYTHON_BIN=${PYTHON:-python3}

if [ -n "${LEAN:-}" ]; then
    LEAN_BIN="$LEAN"
elif command -v lean >/dev/null 2>&1; then
    LEAN_BIN=lean
elif [ -x "${HOME:-}/.elan/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/bin/lean"
else
    echo 'Expected Lean 4.36.0 on PATH (or set LEAN=/path/to/lean).' >&2
    exit 1
fi

version=$("$LEAN_BIN" --version)
printf '%s\n' "$version"
case "$version" in
    'Lean (version 4.36.0,'*) ;;
    *) echo 'Expected Lean 4.36.0 on PATH (or set LEAN=/path/to/lean).' >&2; exit 1 ;;
esac

BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT

: > "$BUILD/axioms.txt"
for f in \
    BM4_67_x7_Cert.lean \
    BM4_68_x13_Cert.lean \
    BM4_69_x14_Cert.lean \
    BM4_70_x15_Cert.lean \
    BM4_83_x1e15_Cert.lean \
    BM4_86_x1e600_Cert.lean
do
    printf 'Checking %s\n' "$f"
    "$LEAN_BIN" -M 3072 -j1 -DwarningAsError=true "$ROOT/$f" >> "$BUILD/axioms.txt"
done

"$PYTHON_BIN" -IB "$ROOT/verify.py" --audit-lean-stdout "$BUILD/axioms.txt" "$@"
