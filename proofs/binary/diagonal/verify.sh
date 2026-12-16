#!/bin/sh
# maxilism | CC BY 4.0
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -IB "$ROOT/verify.py" "$@"
if [ "$#" -eq 0 ]; then
    python3 -IB "$ROOT/loader_checks.py"
fi
