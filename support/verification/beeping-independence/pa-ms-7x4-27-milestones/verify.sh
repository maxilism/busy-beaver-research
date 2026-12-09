#!/bin/sh
set -eu
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LEAN_BIN="${LEAN_BIN:-${LEAN:-$(command -v lean || echo "$HOME/.local/bin/lean")}}"
export LEAN_BIN
"$LEAN_BIN" -M 3072 -j1 -DwarningAsError=true "$DIR/BeeperPA_7x4_27.lean" >/dev/null
python3 -IB "$DIR/verify.py"
