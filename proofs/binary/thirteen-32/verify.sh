#!/bin/sh
# maxilism | CC BY 4.0
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -IBS "$ROOT/verify.py"
if [ "$#" -gt 0 ]; then
    exec python3 -IBS "$ROOT/compile.py" "$@"
fi
