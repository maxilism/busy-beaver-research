#!/bin/sh
# Run with Coq 8.20.1 and curl on PATH.
set -eu
proof_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
cd "$build_dir"
mkdir busycoq c4
busycoq=https://raw.githubusercontent.com/meithecatte/busycoq/bd2e36f6aa204eb011742d2ca6c8741102b2e59e/verify
upstream=https://raw.githubusercontent.com/jeff87654/busy-beaver/830ef24141c48b7e779e4d8a024440ea6e36c26f/BB11/verify_c4/multifile
for module in LibTactics Helper TM Compute Flip TranslatedCyclers DirectedCompute Subtape Permute Individual; do
    curl -fsSL --retry 2 "$busycoq/$module.v" -o "busycoq/$module.v"
    coqc -q -Q busycoq BusyCoq "busycoq/$module.v"
done
for module in BB112 Individual112 BB11_C4 BB11_C4_bound; do
    curl -fsSL --retry 2 "$upstream/$module.v" -o "c4/$module.v"
    coqc -q -Q busycoq BusyCoq -Q c4 BB8 "c4/$module.v"
done
cp "$proof_dir/StartD.v" c4/
coqc -q -Q busycoq BusyCoq -Q c4 BB8 c4/StartD.v
