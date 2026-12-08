#!/bin/sh
# maxilism | CC BY 4.0
set -eu
if [ "$#" -ne 0 ]; then
    echo "Usage: $0" >&2
    exit 2
fi
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum --strict -c SHA256SUMS
else
    shasum -a 256 -c SHA256SUMS
fi
python3 -IB verify.py
