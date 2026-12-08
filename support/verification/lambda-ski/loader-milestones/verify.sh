#!/bin/sh
# maxilism | CC BY 4.0
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -IB "$here/check_lam.py"
python3 -IB "$here/verify.py"
