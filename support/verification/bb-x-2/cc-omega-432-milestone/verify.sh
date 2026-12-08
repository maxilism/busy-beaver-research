#!/bin/sh
# maxilism | CC BY 4.0
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -IB "$root/verify.py" "$@"
