#!/bin/sh
set -eu
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS
else
    shasum -a 256 -c SHA256SUMS
fi
python3 -IB verify.py
node replay.mjs
python3 -IB ternary/verify_ternary.py
python3 -IB ternary/verify_composition.py
