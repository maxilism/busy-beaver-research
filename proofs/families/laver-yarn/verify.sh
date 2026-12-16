#!/bin/sh
# maxilism | CC BY 4.0
set -eu
case "$#:${1-}" in
    0:|1:--full) ;;
    *) echo 'usage: verify.sh [--full]' >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
python3 -IB binary.py
python3 -IB colors.py
python3 -IB finite.py
if [ "$#" -eq 1 ]; then
    python3 -IB replay.py
fi
