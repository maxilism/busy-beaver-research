#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cc -std=c99 -O3 -Wall -Wextra "$here/checkpoints.c" -o "$build/checkpoints"
python3 -IB "$here/verify.py" "$build/checkpoints"
