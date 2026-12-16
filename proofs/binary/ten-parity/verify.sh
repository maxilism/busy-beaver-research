#!/bin/sh
# Coq 8.20.1. Build sequentially; no precompiled proofs are used.
set -eu
# Limit the OCaml 5 domain reservation and collect more often during n1's
# long literal boot. The caller can override these GC settings.
: "${OCAMLRUNPARAM:=d=1,o=40}"
export OCAMLRUNPARAM
proof_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
busy_rev=bd2e36f6aa204eb011742d2ca6c8741102b2e59e
n1_rev=830ef24141c48b7e779e4d8a024440ea6e36c26f
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
# Optional local git clones (read the pinned commit, not the working tree).
get_source() {
    if [ -n "$1" ]; then
        git -C "$1" show "$3:$4" > "$5"
    else
        curl -fsSL --retry 2 "https://raw.githubusercontent.com/$2/$3/$4" -o "$5"
    fi
}
# Resolve any relative clone paths before entering the temporary directory.
if [ -n "${BUSYCOQ_REPO:-}" ]; then BUSYCOQ_REPO=$(cd "$BUSYCOQ_REPO" && pwd); fi
if [ -n "${N1_REPO:-}" ]; then N1_REPO=$(cd "$N1_REPO" && pwd); fi
cd "$build_dir"
mkdir busycoq n1 parity
compile() {
    printf 'Checking %s\n' "$1" >&2
    coqc -q -Q busycoq BusyCoq -Q n1 BB8 -Q parity TenParity "$1"
}
busy_modules='LibTactics Helper TM Compute Flip TranslatedCyclers DirectedCompute Subtape Permute Individual'
n1_modules='BB102 Individual102 BB10_n1 BB10_lead_1RB0RA BB10_lead_bound BB10_champion_1RB1RA BB10_champion_bound BB10_lead_vs_champion BB10_n1_bound BB10_n1_exact BB10_n1_fgh'
# Snapshot all inputs before doing minutes of proof checking.
for m in $busy_modules; do
    get_source "${BUSYCOQ_REPO:-}" meithecatte/busycoq "$busy_rev" "verify/$m.v" "busycoq/$m.v"
done
for m in $n1_modules; do
    get_source "${N1_REPO:-}" jeff87654/busy-beaver "$n1_rev" "BB10/verify/multifile/$m.v" "n1/$m.v"
done
cp "$proof_dir/BlankRun.v" "$proof_dir/Comparison.v" parity/
for m in $busy_modules; do compile "busycoq/$m.v"; done
for m in $n1_modules; do compile "n1/$m.v"; done
compile parity/BlankRun.v
compile parity/Comparison.v > comparison.log
# The last file prints the assumptions of just the unconditional comparison.
grep -Fx 'Closed under the global context' comparison.log
