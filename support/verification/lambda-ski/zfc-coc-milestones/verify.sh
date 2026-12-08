#!/bin/sh
# maxilism | CC BY 4.0
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec python3 -IB "$here/verify.py"
