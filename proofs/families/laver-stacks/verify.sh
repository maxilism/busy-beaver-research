#!/bin/sh
# maxilism | CC BY 4.0
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec python3 -IBS "$ROOT/verify.py" "$@"
