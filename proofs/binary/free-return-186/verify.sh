#!/bin/sh
# maxilism | CC BY 4.0
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
PYTHON_BIN=${PYTHON:-python3}
"$PYTHON_BIN" -IB "$ROOT/verify.py" "$@"
