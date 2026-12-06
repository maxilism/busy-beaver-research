#!/bin/sh
# Compile Lean 4.36.0 proofs from cold start into a temporary directory (leaving
# no .olean files behind), audit all #print axioms outputs, and run verify.py.
#
# Original verification script © 2026 maxilism (CC BY 4.0).
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LEAN_BIN=${LEAN:-lean}
PYTHON_BIN=${PYTHON:-python3}

version=$("$LEAN_BIN" --version)
printf '%s\n' "$version"
case "$version" in
    'Lean (version 4.36.0,'*) ;;
    *) echo 'Expected Lean 4.36.0 on PATH (or set LEAN=/path/to/lean).' >&2; exit 1 ;;
esac

BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
export LEAN_PATH="$BUILD"

printf 'Checking lean/MacroReturnKernel.lean\n'
"$LEAN_BIN" -DwarningAsError=true -o "$BUILD/MacroReturnKernel.olean" "$ROOT/lean/MacroReturnKernel.lean"

printf 'Checking lean/HydraMacro.lean\n'
"$LEAN_BIN" -DwarningAsError=true -o "$BUILD/HydraMacro.olean" "$ROOT/lean/HydraMacro.lean"

printf 'Checking lean/BB22_23_Proofs.lean\n'
"$LEAN_BIN" -DwarningAsError=true "$ROOT/lean/BB22_23_Proofs.lean" > "$BUILD/axioms.txt"

"$PYTHON_BIN" -B "$ROOT/verify.py" --audit-lean-stdout "$BUILD/axioms.txt"
