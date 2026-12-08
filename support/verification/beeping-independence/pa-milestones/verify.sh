#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -IB verify.py
if [ "${1:-}" = "--lean" ]; then
    lean -DwarningAsError=true BeeperPA20.lean
fi
