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

printf 'Checking EboBin.lean\n'
"$LEAN_BIN" -DwarningAsError=true "$ROOT/EboBin.lean" > "$BUILD/axioms_bin.txt"

printf 'Checking EboTrimProof.lean\n'
"$LEAN_BIN" -DwarningAsError=true "$ROOT/EboTrimProof.lean" > "$BUILD/axioms_trim.txt"

cat "$BUILD/axioms_bin.txt" "$BUILD/axioms_trim.txt" > "$BUILD/axioms.txt"

"$PYTHON_BIN" -IB "$ROOT/verify_ebo_trim.py" --audit-lean-stdout "$BUILD/axioms.txt"
