#!/bin/sh
# maxilism | CC BY 4.0
set -eu

case "$#:${1-}" in
    0:|1:--full) ;;
    *) echo 'usage: verify.sh [--full]' >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
python3 -IB verify.py "$@"
