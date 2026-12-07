#!/bin/sh
# maxilism | CC BY 4.0
set -eu
cd "$(dirname "$0")"
exec python3 -IB verify_bpss_40_42.py "$@"
