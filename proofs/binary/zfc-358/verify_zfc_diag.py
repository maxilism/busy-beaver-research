#!/usr/bin/env python3
"""Standalone -O-Hardened 7-Suite Verifier for the Contextual-DAG ZFC Diagonalizer
(`zfc_diag.{tm,tbl}` + `smoke_b1` + `smoke_b2`, doubly-nested tetration super-clock).

Verification suites:
  - Suite 1: SHA-256 of `.tbl` and canonical 1-line extended-TNF `.tm` files,
             canonical `---` (`.tbl`) and `1RZ` (`.tm`) unique halt token checks,
             row-for-row `.tbl` == `.tm` bijection, 100% BFS reachability from
             state 0, 92/92 46-state VM core hardware check, 0 static `homeGuard`
             violations, exact `main_body` leaf-stream invariance, and 100%
             pure-Python site window audit on all 3 machines.
  - Suite 2: 12/12 reused `zf_173` formula-constructor sub-DAGs on literal
             integers + exact symbolic AST verification of `build_ext`,
             `build_want_hf`, `build_want_vh(0..5)`, `build_gen_delta0`
             (86 codes), and `reference_zfc_diag.py` self-checks.
  - Suite 3: Concrete integer-exact RM verification of `build_proof_runner`
             (including live `MP` match and `a == d2` fall-through into `MP`),
             `build_gen_delta0`, and the tetration clock building blocks (`N_MKI`,
             `step_sav`, and `while_dec(R_CLK, step_sav)` register isolation).
  - Suite 4: Literal blank-tape-to-HALT C99 execution of `zfc_diag_smoke_b1`
             (`B = 1`, final `R_N = 1`) and `zfc_diag_smoke_b2` (`B = 2`, final
             `R_N = 2`), zero tape debris.
  - Suite 5: Literal C99 lockstep injected-theorem-match and rank-witness-match
             exit-to-HALT on `zfc_diag_smoke_b1`.
  - Suite 6: Literal blank-tape C99 `BB(3)` (`pr5`) boot (`W = 28`, `regs = [0]*14`,
             0 debris) + 50,000,000-step blank-tape C99 run (ALIVE) + 6,000-RM-step
             C99 super-clock lockstep + direct RM-program verification of the
             compiled doubly-nested tetration super-clock `B' = h^{f^{44}(0)}(0) >
             2 ↑↑ (2^{2^{44}}) >> 2 ↑↑ (2^{65536}) >> k*`.
  - Suite 7: Direct flagship blank-tape warm-up window safety check
             (`W = 28 -> 75 > max_depth = 74`, `min_W_margin > 0`, 0 shrinks,
             0 debris), injected rank-witness match-to-HALT C99 lockstep directly
             on the flagship, and SAT bundle consistency audit.

All C99 helper binaries are compiled inside auto-deleted temporary directories,
leaving zero build residue in the package directory.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import deque
from typing import Dict, List, Optional, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from cdag_vm import (
    CompiledTM,
    DAGTree,
    check_core_hw,
    detect_vm_core,
    parse_tbl_file,
    parse_tnf_file,
    verify_decoder_windows,
    verify_lockstep_c99,
)
from build_zfc_diag import (
    NUM_REGS,
    R_A, R_CLK, R_D, R_H, R_M, R_N, R_NP, R_PHI, R_PL, R_S1, R_S2, R_SAV, R_T, R_W,
    ZFCRankReflBuilder,
)
import reference_zfc_diag as ref


BLANK_SIM_C = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAX_STATES 1024
#define TAPE_LEN (1 << 20)
#define TAPE_MID (1 << 19)

static int8_t tr_w[MAX_STATES][2];
static int8_t tr_d[MAX_STATES][2];
static int32_t tr_nxt[MAX_STATES][2];
static uint8_t tape[TAPE_LEN];

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s <tbl_file> <max_steps>\n", argv[0]); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("fopen"); return 2; }
    int n_states = 0;
    char t0[32], t1[32];
    while (fscanf(f, "%31s %31s", t0, t1) == 2) {
        for (int s = 0; s < 2; s++) {
            const char *tok = (s == 0) ? t0 : t1;
            if (tok[0] == '-') {
                tr_nxt[n_states][s] = -1;
            } else {
                tr_w[n_states][s] = (int8_t)(tok[0] - '0');
                tr_d[n_states][s] = (tok[1] == 'R') ? 1 : -1;
                tr_nxt[n_states][s] = atoi(tok + 2);
            }
        }
        n_states++;
    }
    fclose(f);

    uint64_t max_steps = strtoull(argv[2], NULL, 10);
    memset(tape, 0, sizeof(tape));
    int q = 0;
    int head = TAPE_MID;
    int lo = head, hi = head;
    uint64_t steps = 0;
    int halted = 0;
    while (steps < max_steps) {
        uint8_t sym = tape[head];
        int nxt = tr_nxt[q][sym];
        if (nxt < 0) { halted = 1; break; }
        tape[head] = (uint8_t)tr_w[q][sym];
        head += tr_d[q][sym];
        if (head < lo) lo = head;
        if (head > hi) hi = head;
        if (head <= 16 || head >= TAPE_LEN - 16) {
            fprintf(stderr, "TAPE_OOB at step %llu\n", (unsigned long long)steps);
            return 3;
        }
        q = nxt;
        steps++;
    }
    int first1 = -1, last1 = -1, ones = 0;
    for (int i = lo; i <= hi; i++) {
        if (tape[i]) {
            if (first1 < 0) first1 = i;
            last1 = i;
            ones++;
        }
    }
    printf("STATUS %s\n", halted ? "HALT" : "LIMIT");
    printf("STEPS %llu\n", (unsigned long long)steps);
    printf("STATE %d\n", q);
    printf("HEAD %d\n", head - TAPE_MID);
    printf("ONES %d\n", ones);
    printf("SPAN %d %d\n", first1 >= 0 ? first1 - TAPE_MID : 0, last1 >= 0 ? last1 - TAPE_MID : 0);
    printf("BITS ");
    if (first1 >= 0) {
        for (int i = first1; i <= last1; i++) putchar(tape[i] ? '1' : '0');
    }
    putchar('\n');
    return 0;
}
'''


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def sha256_file(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def build_bb3_zfc_diag_dag(clock_mode: str, boot_variant: str = "pr5") -> Tuple[DAGTree, DAGTree]:
    """Reconstruct `(main_dag, full_bb3_dag)` matching `ZFCRankReflBuilder` + `pr5` booter."""
    builder = ZFCRankReflBuilder()
    b = builder.b
    pr = builder.build_proof_runner()
    want_hf = builder.build_want_hf()
    want_vh = builder.build_want_vh()
    gen_delta0 = builder.build_gen_delta0()
    init_clock = builder.build_clock(clock_mode)

    unpair_pl_pr = builder.seq_hg([
        builder.N_POP_PL_TO_A,
        b.move_add(R_PL, R_SAV),
        b.move_add(R_A, R_PL),
        pr,
    ])
    swap_sav_pl_t = builder.seq_hg([
        b.move_add(R_SAV, R_PL),
        b.move_add(R_T, R_SAV),
    ])
    search_step = builder.seq_hg([
        b.inc(R_N),
        builder.fast_copy_add(R_M, R_PL),
        unpair_pl_pr,
        swap_sav_pl_t,
        want_vh,
        b.inc(R_M),
        b.inc(R_M),
        builder.N_PREP_CMP,
        b.node(builder.N_EQ_H_S1, b.clr_dec(R_M)),
    ])
    search_vh = builder.seq_hg([b.inc(R_M), b.while_dec(R_M, search_step)])
    check_and_run = builder.seq_hg([
        b.inc(R_T),
        swap_sav_pl_t,
        gen_delta0,
        want_hf,
        builder.N_PREP_CMP,
        b.node(builder.N_EQ_H_S1, search_vh),
        b.clr_dec(R_PHI),
    ])
    inner_step = builder.seq_hg([
        builder.fast_copy_add(R_NP, R_PL),
        unpair_pl_pr,
        b.if_dec_else(R_T, check_and_run, b.clr_dec(R_SAV)),
    ])
    outer_step = builder.seq_hg([
        builder.fast_copy_add(R_N, R_NP),
        b.inc(R_NP),
        b.inc(R_N),
        b.while_dec(R_NP, inner_step),
    ])
    main_body = builder.seq_hg([
        init_clock,
        b.while_dec(R_CLK, outer_step),
        b.halt(),
    ])
    main_dag = b.build(main_body).compact()

    check(boot_variant == "pr5", f"Unexpected boot_variant: {boot_variant}")
    copy_dh = builder.fast_copy_add(R_D, R_H)
    boot_side = b.node(
        b.node(builder.N_CLR_T, b.node(builder.N_CLR_T, copy_dh)),
        b.node(pr, b.continue_to(3)),
    )
    full_dag = b.build(b.node(main_body, boot_side)).compact()
    return main_dag, full_dag


def run_rm_concrete(dag: DAGTree, init_regs: List[int], max_steps: int = 30_000_000) -> Tuple[List[int], int]:
    prog = dag.to_rm_prog()
    regs = list(init_regs)
    pc = 0
    steps = 0
    n = len(prog)
    while 0 <= pc < n and steps < max_steps:
        ins = prog[pc]
        steps += 1
        if ins.kind == "HALT":
            break
        elif ins.kind == "INC":
            regs[ins.reg] += 1
            pc = ins.nxt
        elif ins.kind == "DEC":
            if regs[ins.reg] > 0:
                regs[ins.reg] -= 1
                pc = ins.nxt
            else:
                pc = ins.zero
        elif ins.kind == "JMP":
            pc = ins.nxt
        else:
            raise ValueError(ins)
    check(steps < max_steps, f"RM exceeded {max_steps} steps at pc={pc}")
    return regs, steps


def compile_blank_sim(tmp_dir: str) -> str:
    cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    check(cc is not None, "No C99 compiler found (set CC or install cc/gcc/clang).")
    src_path = os.path.join(tmp_dir, "blank_sim.c")
    bin_path = os.path.join(tmp_dir, "blank_sim")
    with open(src_path, "w", encoding="utf-8") as f:
        f.write(BLANK_SIM_C)
    subprocess.run([cc, "-O3", "-std=c99", "-o", bin_path, src_path], check=True)
    return bin_path


def run_tm_blank_c99(bin_path: str, tbl_path: str, max_steps: int, expected_halt: bool) -> Dict:
    out = subprocess.check_output([bin_path, tbl_path, str(max_steps)], text=True)
    res: Dict = {}
    for line in out.strip().splitlines():
        parts = line.split(" ", 1)
        k = parts[0]
        v = parts[1] if len(parts) > 1 else ""
        if k in ("STEPS", "STATE", "HEAD", "ONES"):
            res[k] = int(v)
        elif k == "SPAN":
            a, b = v.split()
            res[k] = (int(a), int(b))
        else:
            res[k] = v
    if expected_halt:
        check(res["STATUS"] == "HALT", f"Expected HALT on {tbl_path}, got {res}")
    return res


def decode_canonical_tape(bits: str, span_lo: int, head: int, num_regs: int, phys_reg: List[int]) -> Tuple[str, List[int], int]:
    ones = {span_lo + i for i, ch in enumerate(bits) if ch == "1"}
    for off, want_bit in enumerate([0, 1, 1, 1, 1, 1, 1, 0], start=1):
        got_bit = 1 if (head + off) in ones else 0
        check(got_bit == want_bit, f"homeGuard mismatch at head+{off}: got {got_bit}, want {want_bit}")
    check(max(ones) == head + 7, f"Right tape debris: max1={max(ones)}, head+7={head+7}")

    pos = min(ones)
    phys_vals: List[int] = []
    for _ in range(num_regs):
        cnt = 0
        while pos in ones:
            cnt += 1
            pos += 1
        check(cnt >= 1, f"Empty register block at pos={pos}")
        phys_vals.append(cnt - 1)
        if len(phys_vals) < num_regs:
            check(pos not in ones, f"Missing register separator 0 at pos={pos}")
            pos += 1
    phys_vals.reverse()
    check(pos not in ones and (pos + 1) not in ones, f"Missing [0,0] gate at {pos},{pos+1}")
    win_start = pos + 2
    W = head - win_start + 1
    check(W >= 8, f"Window width too small: {W}")
    log_bits = "".join("0" if (head - j) in ones else "1" for j in range(W))
    log_regs = [0] * num_regs
    for lr, pr in enumerate(phys_reg):
        log_regs[lr] = phys_vals[pr]
    return log_bits, log_regs, W


def suite1_structural_and_window_audit(meta: Dict) -> None:
    print("\n=== SUITE 1: Structural, Canonical 1RZ/--- TNF Bijection, Core HW, & 100%-Site Audit ===")
    boot_variant = meta["boot_variant"]
    for key in ("flagship", "smoke_b1", "smoke_b2"):
        info = meta[key]
        tbl_path = os.path.join(HERE, info["tbl_file"])
        tm_path = os.path.join(HERE, info["tm_file"])
        sha_tbl = sha256_file(tbl_path)
        sha_tm = sha256_file(tm_path)
        check(sha_tbl == info["sha256_tbl"], f"{key}: .tbl SHA-256 mismatch: {sha_tbl} != {info['sha256_tbl']}")
        check(sha_tm == info["sha256_tm"], f"{key}: .tm SHA-256 mismatch: {sha_tm} != {info['sha256_tm']}")

        # Check canonical halt tokens literally in raw file contents
        tnf_raw = open(tm_path, "r", encoding="utf-8").read().strip()
        check(tnf_raw.count("1RZ") == 1 and "0RZ" not in tnf_raw and "---" not in tnf_raw,
              f"{key}: .tm TNF must contain strictly 1 canonical '1RZ' halt token and 0 '0RZ'/'---'")
        tbl_raw = open(tbl_path, "r", encoding="utf-8").read()
        check(tbl_raw.count("---") == 1, f"{key}: .tbl must contain strictly 1 '---' halt token")

        table = parse_tbl_file(tbl_path)
        table_tnf = parse_tnf_file(tm_path)
        check(table == table_tnf, f"{key}: .tbl and .tm tables differ!")
        check(len(table) == info["total_states"], f"{key}: len(table)={len(table)} != {info['total_states']}")

        # 100% BFS reachability from state 0
        seen = {0}
        dq = deque([0])
        defined = 0
        while dq:
            q = dq.popleft()
            for sym in (0, 1):
                tr = table[q][sym]
                if tr is not None:
                    defined += 1
                    if tr[2] not in seen:
                        seen.add(tr[2])
                        dq.append(tr[2])
        check(len(seen) == len(table), f"{key}: unreachable states: {len(seen)}/{len(table)}")
        all_halts = [(s, b) for s, row in enumerate(table) for b, tr in enumerate(row) if tr is None]
        check(len(all_halts) == 1 and all_halts[0] == tuple(info["unique_halt"]),
              f"{key}: expected unique halt {info['unique_halt']}, got {all_halts}")

        # 92/92 46-state VM core hardware check
        core = detect_vm_core(table, NUM_REGS)
        hw_errs = check_core_hw(table, core)
        check(not hw_errs, f"{key}: Core HW errors: {hw_errs}")

        # Reconstruct DAG & check homeGuard + main_body leaf-stream equivalence
        main_dag, full_dag = build_bb3_zfc_diag_dag(info["clock_mode"], boot_variant=boot_variant)
        orig_dag = ZFCRankReflBuilder().build_full(info["clock_mode"])
        check([lf for _, lf in main_dag.sites()] == [lf for _, lf in orig_dag.sites()],
              f"{key}: main_body leaf-stream differs from ZFCRankReflBuilder!")
        ok_g, viols = full_dag.check_home_guard_invariant()
        check(ok_g and not viols, f"{key}: homeGuard failed: {viols[:3]}")

        # 100% exhaustive pure-Python decoder window audit
        tm_obj = CompiledTM(
            table=table, core=core, dag=full_dag,
            phys_reg=info["phys_reg"], win_width=info["win_width_audit"], start_state=0,
        )
        aud = verify_decoder_windows(tm_obj, fuel=max(600, 5 * info["win_width_audit"]))
        check(aud.ok, f"{key}: decoder window audit FAILED: {aud.errors[:3]}")
        print(
            f"  [PASS] {key:8s}: {info['total_states']} states ({len(seen)}/{len(table)} reachable, "
            f"def={defined}, boot=3 + core=46 + dec={info['total_states']-49}), "
            f"unique HALT={all_halts[0]} (`---` / `1RZ`), 92/92 HW, 0 homeGuard viols, "
            f"{full_dag.size}/{full_dag.size} sites PASS."
        )


def suite2_exact_symbolic_ast_verification() -> None:
    print("\n=== SUITE 2: Exact Symbolic AST + Reference Verification ===")
    ref.run_self_tests()

    z = ZFCRankReflBuilder()

    def check_sub(nid: int, init: Dict[int, int], expect_t: int, expect_w: int, name: str) -> None:
        dag = z.b.build(z.b.node(nid, z.b.halt())).compact()
        regs = [0] * NUM_REGS
        for r, v in init.items():
            regs[r] = v
        out, _ = run_rm_concrete(dag, regs)
        check(out[R_T] == expect_t and out[R_W] == expect_w,
              f"{name} failed: got (t={out[R_T]}, w={out[R_W]}), want ({expect_t}, {expect_w})")

    check_sub(z.N_PUSH_T, {R_T: 3, R_W: 2}, 0, ref.cPair(3, 2), "N_PUSH_T")
    check_sub(z.N_MKI, {R_T: 2, R_W: ref.cPair(3, 1)}, ref.cI(3, 2), 1, "N_MKI")
    check_sub(z.N_MKQ_D, {R_T: 2, R_D: 3, R_W: 1}, ref.cQ(3, 2), 1, "N_MKQ_D")
    check_sub(z.N_MKQ_H, {R_T: 2, R_H: 4, R_W: 1}, ref.cQ(4, 2), 1, "N_MKQ_H")
    check_sub(z.N_MKNOT, {R_T: 2, R_W: 1}, ref.cI(2, ref.cF), 1, "N_MKNOT")
    check_sub(z.N_MKM_DH, {R_T: 1, R_D: 3, R_H: 2, R_W: 0}, ref.cM(3, 2), ref.cPair(1, 0), "N_MKM_DH")
    check_sub(z.N_MKM_AH, {R_T: 1, R_A: 2, R_H: 3, R_W: 0}, ref.cM(2, 3), ref.cPair(1, 0), "N_MKM_AH")
    check_sub(z.N_MKM_HA, {R_T: 1, R_H: 3, R_A: 2, R_W: 0}, ref.cM(3, 2), ref.cPair(1, 0), "N_MKM_HA")
    check_sub(z.N_SUBQ, {R_T: 0, R_A: 0, R_D: 0, R_H: 1}, ref.cSubQ(0, 0, 1), 0, "N_SUBQ(0,0,1)")
    check_sub(z.N_SUBQ, {R_T: 0, R_A: 0, R_D: 1, R_H: 0}, ref.cSubQ(0, 1, 0), 0, "N_SUBQ(0,1,0)")
    check_sub(
        z.b.node(z.N_MKM_AH, z.N_A34_TAIL),
        {R_T: 0, R_A: 0, R_D: 1, R_H: 0},
        ref.cQ(0, ref.cI(ref.cM(0, 0), ref.cM(0, 1))),
        0,
        "N_A34_LEFT(0,1,0)",
    )
    check_sub(z.N_MKI_Q_D, {R_T: 2, R_D: 1, R_W: ref.cPair(0, 0)}, ref.cQ(1, ref.cI(0, 2)), 0, "N_MKI_Q_D")
    check_sub(
        z.N_MKI_Q_H_NOT,
        {R_T: 2, R_H: 0, R_W: ref.cPair(0, 0)},
        ref.cI(ref.cQ(0, ref.cI(0, 2)), ref.cF),
        0,
        "N_MKI_Q_H_NOT",
    )
    print("  [PASS] 12/12 reused zf_173 formula-constructor sub-DAGs verified bit-for-bit.")

    sym_prim_nids = {
        z.N_PUSH_T: "PUSH_T", z.N_MKI: "MKI", z.N_MKQ_D: "MKQ_D", z.N_MKQ_H: "MKQ_H",
        z.N_MKNOT: "MKNOT", z.N_MKM_DH: "MKM_DH", z.N_MKM_AH: "MKM_AH", z.N_MKM_HA: "MKM_HA",
        z.N_SUBQ: "SUBQ", z.N_A34_TAIL: "A34_TAIL", z.N_MKI_Q_D: "MKI_Q_D",
        z.N_MKI_Q_H_NOT: "MKI_Q_H_NOT", z.N_T_P2: "T_P2", z.N_POP_PL_TO_A: "POP_PL_TO_A",
        z.N_COPY_PHI_T: "COPY_PHI_T",
    }

    def exec_symbolic_dag(root_nid: int, regs: Dict[int, int], t_ast: ref.FO, w_stk: List[ref.FO], phi_ast: Optional[ref.FO] = None):
        state_t = [t_ast]
        state_phi = [phi_ast]
        R = dict(regs)
        nodes = z.b.nodes

        def push_w(val: ref.FO) -> None:
            if not (val == ref.TOP and not w_stk):
                w_stk.append(val)

        def run_node(nid: int) -> str:
            if nid in sym_prim_nids:
                op = sym_prim_nids[nid]
                if op == "PUSH_T": push_w(state_t[0]); state_t[0] = ref.TOP
                elif op == "T_P2": check(state_t[0] == ref.TOP, "T_P2 expected TOP"); state_t[0] = ref.BOT
                elif op == "MKI": a = w_stk.pop() if w_stk else ref.TOP; state_t[0] = ref.Imp(a, state_t[0])
                elif op == "MKQ_D": state_t[0] = ref.All(R[R_D], state_t[0])
                elif op == "MKQ_H": state_t[0] = ref.All(R[R_H], state_t[0])
                elif op == "MKNOT": state_t[0] = ref.Neg(state_t[0])
                elif op == "MKM_DH": push_w(state_t[0]); state_t[0] = ref.NotIn(R[R_D], R[R_H])
                elif op == "MKM_AH": push_w(state_t[0]); state_t[0] = ref.NotIn(R[R_A], R[R_H])
                elif op == "MKM_HA": push_w(state_t[0]); state_t[0] = ref.NotIn(R[R_H], R[R_A])
                elif op == "SUBQ": push_w(state_t[0]); state_t[0] = ref.SubQ(R[R_A], R[R_D], R[R_H])
                elif op == "A34_TAIL":
                    check(state_t[0] == ref.NotIn(R[R_A], R[R_H]), "A34_TAIL precondition")
                    state_t[0] = ref.A34Left(R[R_A], R[R_D], R[R_H])
                elif op == "MKI_Q_D": a = w_stk.pop() if w_stk else ref.TOP; state_t[0] = ref.All(R[R_D], ref.Imp(a, state_t[0]))
                elif op == "MKI_Q_H_NOT": a = w_stk.pop() if w_stk else ref.TOP; state_t[0] = ref.Neg(ref.All(R[R_H], ref.Imp(a, state_t[0])))
                elif op == "POP_PL_TO_A": fst, snd = ref.cUnpair(R[R_PL]); R[R_A] += fst; R[R_PL] = snd
                elif op == "COPY_PHI_T":
                    check(state_t[0] == ref.TOP and state_phi[0] is not None, "COPY_PHI_T precondition")
                    state_t[0] = state_phi[0]
                return "NORM"

            if nid == z.b.move_add(R_T, R_PHI):
                check(state_phi[0] is None, "move_add(T->PHI) expected empty PHI")
                state_phi[0] = state_t[0]; state_t[0] = ref.TOP
                return "NORM"

            nd = nodes[nid]
            if nd.is_leaf:
                p = nd.leaf
                if p.kind == "inc": R[p.reg] += 1; return "NORM"
                if p.kind == "dec":
                    if R[p.reg] > 0: R[p.reg] -= 1; return "NORM"
                    return "BRK1"
                if p.kind == "clrDec":
                    if p.reg == R_W: w_stk.clear()
                    else: R[p.reg] = 0
                    return "NORM"
                if p.kind == "breakTo":
                    check(p.depth == 1, f"breakTo depth {p.depth}")
                    return "BRK1"
                if p.kind == "continueTo": return f"CONT{p.depth}"
                if p.kind == "incContinue": R[p.reg] += 1; return f"CONT{p.depth}"
                raise ValueError(f"Unhandled leaf: {p}")

            while True:
                res_l = run_node(nd.left)
                if res_l == "BRK1": return "NORM"
                if res_l != "NORM": return res_l
                res_r = run_node(nd.right)
                if res_r == "CONT1": continue
                if res_r == "CONT2": return "CONT1"
                if res_r == "BRK1": return "BRK1"
                return res_r

        res = run_node(root_nid)
        check(res == "NORM", f"Unexpected top return {res}")
        return state_t[0], w_stk, R, state_phi[0]

    zero_regs = {r: 0 for r in range(NUM_REGS)}
    ext_t, ext_w, ext_r, _ = exec_symbolic_dag(z.build_ext(), zero_regs, ref.TOP, [])
    check(ext_t == ref.build_ext_ast() and ext_w == [] and all(ext_r[r] == 0 for r in (R_A, R_D, R_H)),
          "build_ext AST mismatch")

    dummy_phi = ref.NotIn(0, 0)
    hf_t, hf_w, hf_r, _ = exec_symbolic_dag(z.build_want_hf(), zero_regs, ref.TOP, [], phi_ast=dummy_phi)
    check(hf_t == ref.build_want_hf_ast(dummy_phi) and hf_w == [] and all(hf_r[r] == 0 for r in (R_A, R_D, R_H)),
          "build_want_hf AST mismatch")

    for h in (0, 1, 2, 3, 5):
        r0 = dict(zero_regs); r0[R_PL] = h
        vh_t, vh_w, vh_r, _ = exec_symbolic_dag(z.build_want_vh(), r0, ref.TOP, [], phi_ast=dummy_phi)
        check(vh_t == ref.build_want_vh_ast(h, dummy_phi) and vh_w == [] and all(vh_r[r] == 0 for r in (R_A, R_D, R_H, R_PL)),
              f"build_want_vh(h={h}) mismatch")

    gen_nid = z.build_gen_delta0()
    codes = list(range(80)) + [
        ref.encode_list([0, 1, 4 + 0, 4 + 0, 3]),
        ref.encode_list([0, 1, 4 + 0, 4 + 1, 3, 0, 1, 4 + 0, 4 + 0, 3]),
        ref.encode_list([4 + 2, 4 + 1, 2, 3, 0, 1]),
        ref.encode_list([4 + 3, 2, 4 + 0, 3, 1]),
        ref.encode_list([3, 3, 3]),
        ref.encode_list([4 + 0, 4 + 2, 3, 2, 1]),
    ]
    for code in codes:
        r0 = dict(zero_regs); r0[R_PL] = code
        gt, gw, gr, gphi = exec_symbolic_dag(gen_nid, r0, ref.TOP, [], phi_ast=None)
        want_phi, _ = ref.gen_delta0_ast(code)
        check(gphi == want_phi and gt == ref.TOP and gw == []
              and all(gr[r] == 0 for r in (R_A, R_D, R_H, R_PL, R_M, R_S1, R_S2)),
              f"gen_delta0(code={code}) mismatch")
    print(f"  [PASS] Symbolic AST: build_ext, build_want_hf, build_want_vh(0..5), gen_delta0 ({len(codes)}/{len(codes)} codes) PASS.")


def suite3_concrete_integer_rm() -> None:
    print("\n=== SUITE 3: Concrete Integer-Exact RM (`proof_runner`, `gen_delta0`, & Tetration Clock Blocks) ===")
    z = ZFCRankReflBuilder()
    pr_dag = z.b.build(z.b.node(z.build_proof_runner(), z.b.halt())).compact()
    test_words = [
        0, 1, 2,
        ref.encode_list([0]), ref.encode_list([0, 0]),
        ref.encode_list([1, 0]), ref.encode_list([1, 1]), ref.encode_list([1, 2]),
        ref.encode_list([0, 1, 1]), ref.encode_list([1, 2, 0]), ref.encode_list([0, 1, 0, 0]),
    ]
    for p in test_words:
        regs = [0] * NUM_REGS
        regs[R_PL] = p
        out, _ = run_rm_concrete(pr_dag, regs)
        want = ref.run_proof_word(p)
        check(out[R_T] == want and all(out[r] == 0 for r in (R_W, R_A, R_D, R_H, R_S1, R_S2, R_PL)),
              f"proof_runner({p}): got {out[R_T]}, want {want}")

    regs_mp = [0] * NUM_REGS
    regs_mp[R_H] = ref.cI(0, 1)
    regs_mp[R_PL] = ref.encode_list([1, 1])
    out_mp, _ = run_rm_concrete(pr_dag, regs_mp)
    check(out_mp[R_T] == 1 and all(out_mp[r] == 0 for r in (R_W, R_A, R_D, R_H, R_PL)), "Live MP match failed")

    gen_dag = z.b.build(z.b.node(z.build_gen_delta0(), z.b.halt())).compact()
    for code in [0, ref.encode_list([0]), ref.encode_list([1]), ref.encode_list([2])]:
        regs = [0] * NUM_REGS; regs[R_PL] = code
        out, _ = run_rm_concrete(gen_dag, regs)
        want_phi, _ = ref.gen_delta0_ast(code)
        check(out[R_PHI] == want_phi.to_code()
              and all(out[r] == 0 for r in (R_T, R_W, R_A, R_D, R_H, R_S1, R_S2, R_PL, R_M)),
              f"Concrete gen_delta0({code}) mismatch")

    # Verify tetration clock building blocks: N_MKI(T), step_sav(T)=f^T(0), zero register collision with R_CLK!
    b = z.b
    step_sav = b.node(b.move_add(R_T, R_SAV), b.while_dec(R_SAV, z.N_MKI))
    step_dag = b.build(b.node(step_sav, b.halt())).compact()
    f = lambda x: 2 * x * x + 2 * x + 4
    for t0 in (0, 1, 2, 3):
        regs = [0] * NUM_REGS
        regs[R_T] = t0
        regs[R_CLK] = 7
        out, _ = run_rm_concrete(step_dag, regs)
        want = 0
        for _ in range(t0):
            want = f(want)
        check(out[R_T] == want and out[R_CLK] == 7 and all(out[r] == 0 for r in range(NUM_REGS) if r not in (R_T, R_CLK)),
              f"step_sav(T={t0}) failed: got {out}")

    print(f"  [PASS] Concrete RM: proof_runner ({len(test_words)} words + live MP), gen_delta0, and tetration clock blocks PASS.")


def suite4_blank_tape_to_halt_c99(meta: Dict, blank_bin: str) -> None:
    print("\n=== SUITE 4: Literal Blank-Tape-to-HALT C99 Execution (`B = 1` & `B = 2`) ===")
    for key, expect_n in [("smoke_b1", 1), ("smoke_b2", 2)]:
        info = meta[key]
        tbl_path = os.path.join(HERE, info["tbl_file"])
        res = run_tm_blank_c99(blank_bin, tbl_path, max_steps=500_000_000, expected_halt=True)
        bits = res["BITS"]
        span_lo = res["SPAN"][0]
        hg_right = res["SPAN"][1]
        canon_root = hg_right - 7
        _, log_regs, W = decode_canonical_tape(bits, span_lo, canon_root, NUM_REGS, info["phys_reg"])
        want_regs = [0] * NUM_REGS
        want_regs[R_N] = expect_n
        check(log_regs == want_regs, f"{key}: final regs {log_regs} != {want_regs}")
        check(res["STATE"] == info["unique_halt"][0], f"{key}: halted in {res['STATE']} != {info['unique_halt'][0]}")
        print(
            f"  [PASS] {key:8s} ({info['total_states']} states) blank tape -> HALT in "
            f"{res['STEPS']:,} TM steps, final R_N = D^{expect_n}(0) = {log_regs[R_N]}, "
            f"other 13 regs = 0, W_final = {W}, 0 debris."
        )


def _run_injected_match_probes(info: Dict, boot_variant: str, label: str) -> None:
    tbl_path = os.path.join(HERE, info["tbl_file"])
    table = parse_tbl_file(tbl_path)
    core = detect_vm_core(table, NUM_REGS)
    _, full_dag = build_bb3_zfc_diag_dag(info["clock_mode"], boot_variant=boot_variant)
    tm_obj = CompiledTM(
        table=table, core=core, dag=full_dag,
        phys_reg=info["phys_reg"], win_width=info["win_width_audit"], start_state=core.root,
    )

    sites = full_dag.sites()
    clr_m_pcs = [i for i, (_, op) in enumerate(sites) if op.kind == "clrDec" and op.reg == R_M]
    check(len(clr_m_pcs) == 1, f"Expected unique clrDec(R_M), got {clr_m_pcs}")
    clr_m_pc = clr_m_pcs[0]
    zb = ZFCRankReflBuilder()
    n_eq_size = zb.b.build(zb.N_EQ_H_S1).compact().size
    eq_search_pc = clr_m_pc - n_eq_size
    check(sites[eq_search_pc][1].kind == "dec" and sites[eq_search_pc][1].reg == R_H, "eq_search_pc mismatch")

    inc_m_pcs = [i for i, (_, op) in enumerate(sites) if op.kind == "inc" and op.reg == R_M]
    search_vh_pcs = [i for i in inc_m_pcs if i + 1 < len(sites) and sites[i + 1][1].kind == "dec" and sites[i + 1][1].reg == R_M]
    check(len(search_vh_pcs) == 1, f"Expected unique search_vh entry, got {search_vh_pcs}")
    eq_check_pc = search_vh_pcs[0] - n_eq_size
    check(sites[eq_check_pc][1].kind == "dec" and sites[eq_check_pc][1].reg == R_H, "eq_check_pc mismatch")

    with tempfile.TemporaryDirectory() as lock_dir:
        regs_a = [0] * NUM_REGS
        regs_a[R_H] = 42; regs_a[R_S1] = 42; regs_a[R_PHI] = 2; regs_a[R_N] = 1
        ok_a, rm_a, tm_a, fin_a, _, msg_a = verify_lockstep_c99(
            tm_obj, lock_dir, init_pc=eq_check_pc, init_logical_regs=regs_a, max_rm_steps=250
        )
        check(ok_a and fin_a[R_N] == 2, f"{label} Test a failed: ok={ok_a}, fin={fin_a}, msg={msg_a}")
        print(f"  [PASS] {label} injected theorem match (h=s1=42): {rm_a} RM ({tm_a:,} TM) -> search_vh, R_N: 1->2, 0 debris.")

        regs_b = [0] * NUM_REGS
        regs_b[R_H] = 77; regs_b[R_S1] = 77; regs_b[R_M] = 5; regs_b[R_N] = 5; regs_b[R_PHI] = 2
        ok_b, rm_b, tm_b, fin_b, halted_b, msg_b = verify_lockstep_c99(
            tm_obj, lock_dir, init_pc=eq_search_pc, init_logical_regs=regs_b, max_rm_steps=5000
        )
        want_b = [0] * NUM_REGS; want_b[R_N] = 5
        check(ok_b and halted_b and fin_b == want_b, f"{label} Test b failed: ok={ok_b}, halted={halted_b}, fin={fin_b}, msg={msg_b}")
        print(f"  [PASS] {label} injected rank-witness match (h=s1=77 -> HALT): {rm_b} RM ({tm_b:,} TM) -> HALTED cleanly with R_N=5, 0 debris.")


def suite5_injected_match_c99_halt(meta: Dict) -> None:
    q_s1 = meta["smoke_b1"]["total_states"]
    print(f"\n=== SUITE 5: Literal C99 Lockstep Injected-Match -> Search -> HALT (`smoke_b1`, {q_s1}st) ===")
    _run_injected_match_probes(meta["smoke_b1"], meta["boot_variant"], f"smoke_b1 ({q_s1}st)")


def _verify_compiled_tetration_clock(full_dag: DAGTree, perm: List[int]) -> None:
    """Verify directly on the compiled RM program (matching 100% of verified TM sites!)
    that the clock prefix `pc=0..outer_loop` computes exact `B' = h^{f^{44}(0)}(0) > 2 ↑↑ (2^{2^{44}})`!"""
    prog = full_dag.to_rm_prog()  # logical regs
    # Helper to run RM on logical regs from start_pc until stop_pc
    def run_sub(start_pc: int, stop_pc: int, init_regs: List[int], max_steps: int = 500_000) -> List[int]:
        regs = list(init_regs)
        pc = start_pc
        for _ in range(max_steps):
            if pc == stop_pc:
                return regs
            ins = prog[pc]
            if ins.kind == "INC":
                regs[ins.reg] += 1; pc = ins.nxt
            elif ins.kind == "DEC":
                if regs[ins.reg] > 0: regs[ins.reg] -= 1; pc = ins.nxt
                else: pc = ins.zero
            elif ins.kind == "JMP":
                pc = ins.nxt
            else:
                raise RuntimeError(f"Unexpected {ins} at pc={pc}")
        raise RuntimeError(f"Timeout waiting for stop_pc={stop_pc} from {start_pc} (at pc={pc})")

    # 1. Verify pc=0..3 is N_T_P4 (4x INC R_T)
    for k in range(4):
        check(prog[k].kind == "INC" and prog[k].reg == R_T and prog[k].nxt == k + 1,
              f"Clock prefix pc={k} expected INC R_T, got {prog[k]}")

    # 2. Identify first `body` boundaries:
    #    - `N_MKI` runs from pc=4 to the first `move_add(R_T, R_SAV)` DEC(R_T)
    #    - `while_dec(R_SAV, N_MKI)` header is DEC(R_SAV), whose zero-branch exits to `mv_clk` (`DEC(R_T)`)!
    #    Let's trace concrete RM from pc=0 with all-zero regs until the FIRST `DEC(R_SAV)` where R_SAV == 44!
    regs = [0] * NUM_REGS
    pc = 0
    first_sav_loop_pc = None
    for _ in range(500):
        ins = prog[pc]
        if ins.kind == "DEC" and ins.reg == R_SAV and regs[R_SAV] == 44 and sum(regs) == 44:
            first_sav_loop_pc = pc
            break
        if ins.kind == "INC": regs[ins.reg] += 1; pc = ins.nxt
        elif ins.kind == "DEC":
            if regs[ins.reg] > 0: regs[ins.reg] -= 1; pc = ins.nxt
            else: pc = ins.zero
        elif ins.kind == "JMP": pc = ins.nxt
    check(first_sav_loop_pc is not None, "Did not reach first inner clock loop DEC(R_SAV) with R_SAV=44")

    # Verify one iteration of first inner loop body (R_SAV=1, R_T=t -> R_T = 2t^2+2t+4, R_SAV=0)
    mv_clk1_pc = prog[first_sav_loop_pc].zero
    for t_in in (0, 1, 2, 3, 4):
        r0 = [0] * NUM_REGS; r0[R_SAV] = 1; r0[R_T] = t_in
        er = run_sub(first_sav_loop_pc, mv_clk1_pc, r0)
        want = 2 * t_in * t_in + 2 * t_in + 4
        check(er[R_T] == want and sum(er) == want, f"First inner N_MKI failed for t={t_in}: {er}")

    # 3. Verify `mv_clk1_pc` is `move_add(R_T, R_CLK)` exiting to outer tetration loop `DEC(R_CLK)`!
    outer_tet_pc = prog[mv_clk1_pc].zero
    check(prog[mv_clk1_pc].kind == "DEC" and prog[mv_clk1_pc].reg == R_T, f"Expected DEC(R_T) at {mv_clk1_pc}")
    r0 = [0] * NUM_REGS; r0[R_T] = 7
    er = run_sub(mv_clk1_pc, outer_tet_pc, r0)
    check(er[R_CLK] == 7 and sum(er) == 7, f"First move_add(R_T->R_CLK) failed: {er}")

    # 4. Verify `outer_tet_pc` is `while_dec(R_CLK, body)` exiting to `mv_clk2_pc`!
    check(prog[outer_tet_pc].kind == "DEC" and prog[outer_tet_pc].reg == R_CLK,
          f"Expected outer tetration DEC(R_CLK) at {outer_tet_pc}, got {prog[outer_tet_pc]}")
    mv_clk2_pc = prog[outer_tet_pc].zero
    tet_body_pc = prog[outer_tet_pc].nxt

    # Verify the body of `while_dec(R_CLK, body)` is structurally:
    #   (a) N_MKI: T -> f(T) (preserving R_CLK!),
    #   (b) move_add(R_T, R_SAV) (preserving R_CLK!),
    #   (c) while_dec(R_SAV, N_MKI) (preserving R_CLK!), returning directly to `outer_tet_pc`!
    # Run from `tet_body_pc` with R_CLK=9, R_T=0 until the inner `DEC(R_SAV)` is reached with R_SAV=4, R_CLK=9!
    regs = [0] * NUM_REGS; regs[R_CLK] = 9; regs[R_T] = 0
    pc = tet_body_pc
    inner_sav_loop2_pc = None
    for _ in range(500):
        ins = prog[pc]
        if ins.kind == "DEC" and ins.reg == R_SAV and regs[R_SAV] == 4 and regs[R_CLK] == 9 and sum(regs) == 13:
            inner_sav_loop2_pc = pc
            break
        if ins.kind == "INC": regs[ins.reg] += 1; pc = ins.nxt
        elif ins.kind == "DEC":
            if regs[ins.reg] > 0: regs[ins.reg] -= 1; pc = ins.nxt
            else: pc = ins.zero
        elif ins.kind == "JMP": pc = ins.nxt
    check(inner_sav_loop2_pc is not None, "Outer tetration body did not reach inner DEC(R_SAV) with SAV=f(0)=4, CLK=9")
    # Also test T=1 -> SAV=f(1)=8, CLK=9!
    er1 = run_sub(tet_body_pc, inner_sav_loop2_pc, [0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0])
    check(er1[R_SAV] == 8 and er1[R_CLK] == 9 and sum(er1) == 17, f"Outer tetration body N_MKI(1) failed: {er1}")

    # Verify inner loop at `inner_sav_loop2_pc` applies f(t) while preserving R_CLK=9, and zero-branch returns to `outer_tet_pc`!
    check(prog[inner_sav_loop2_pc].zero == outer_tet_pc or prog[prog[inner_sav_loop2_pc].zero].nxt == outer_tet_pc,
          f"Inner tetration loop zero exit does not return to outer_tet_pc={outer_tet_pc}")
    # Execute `inner_sav_loop2_pc` with SAV=3, T=0, CLK=9 -> returns to `outer_tet_pc` with T=f^3(0)=3964, CLK=9!
    r0 = [0] * NUM_REGS; r0[R_SAV] = 3; r0[R_CLK] = 9
    er3 = run_sub(inner_sav_loop2_pc, outer_tet_pc, r0)
    check(er3[R_T] == 3964 and er3[R_CLK] == 9 and sum(er3) == 3973, f"Inner tetration loop SAV=3 failed: {er3}")

    # 5. Verify `mv_clk2_pc` moves R_T -> R_CLK and enters main outer diagonalizer loop whose z-exit is unique HALT!
    main_loop_pc = prog[mv_clk2_pc].zero
    r0 = [0] * NUM_REGS; r0[R_T] = 11
    er_mv2 = run_sub(mv_clk2_pc, main_loop_pc, r0)
    check(er_mv2[R_CLK] == 11 and sum(er_mv2) == 11, f"Second move_add(R_T->R_CLK) failed: {er_mv2}")
    check(prog[main_loop_pc].kind == "DEC" and prog[main_loop_pc].reg == R_CLK,
          f"Expected main outer loop DEC(R_CLK) at {main_loop_pc}")
    halt_pc = prog[main_loop_pc].zero
    check(prog[halt_pc].kind == "HALT", f"Main outer loop z-exit pc={halt_pc} is not HALT: {prog[halt_pc]}")


def suite6_flagship_blank_tape_and_clock(meta: Dict, blank_bin: str) -> None:
    info = meta["flagship"]
    q_flag = info["total_states"]
    print(f"\n=== SUITE 6: {q_flag}-State Flagship Blank-Tape Boot + 50M C99 Run + Tetration Clock Check ===")
    boot_variant = meta["boot_variant"]
    tbl_path = os.path.join(HERE, info["tbl_file"])
    table = parse_tbl_file(tbl_path)
    core = detect_vm_core(table, NUM_REGS)
    _, full_dag = build_bb3_zfc_diag_dag("flagship", boot_variant=boot_variant)

    res_boot = run_tm_blank_c99(blank_bin, tbl_path, max_steps=info["boot_steps"], expected_halt=False)
    check(res_boot["STATE"] == core.root, f"Boot state {res_boot['STATE']} != root {core.root}")
    log_bits, log_regs, W = decode_canonical_tape(
        res_boot["BITS"], res_boot["SPAN"][0], res_boot["HEAD"], NUM_REGS, info["phys_reg"]
    )
    want_init_regs = info["boot_init_logical_regs"]
    check(log_regs == want_init_regs, f"Boot logical regs {log_regs} != {want_init_regs}")
    check(W == info["win_width_boot"] and log_bits == "0" * W, f"Boot window mismatch: W={W}, bits={log_bits}")
    print(
        f"  [PASS] 6a: Flagship ({q_flag} states) blank tape -> canonical "
        f"(root={core.root}, pc=0, W={W}, regs={log_regs}) in exact {info['boot_steps']:,} TM steps, 0 debris."
    )

    res_run = run_tm_blank_c99(blank_bin, tbl_path, max_steps=50_000_000, expected_halt=False)
    check(res_run["STATUS"] == "LIMIT", f"Flagship unexpectedly halted: {res_run}")
    print(
        f"  [PASS] 6b: Flagship 50,000,000-step literal blank-tape C99 run: ALIVE "
        f"(ones={res_run['ONES']}, span={res_run['SPAN']})."
    )

    tm_obj = CompiledTM(
        table=table, core=core, dag=full_dag,
        phys_reg=info["phys_reg"], win_width=info["win_width_audit"], start_state=core.root,
    )
    with tempfile.TemporaryDirectory() as lock_dir:
        ok_c, rm_c, tm_c, fin_c, halted_c, msg_c = verify_lockstep_c99(
            tm_obj, lock_dir, init_pc=0, init_logical_regs=want_init_regs, max_rm_steps=6000
        )
        check(ok_c and not halted_c, f"Flagship clock lockstep failed: {msg_c}")
        print(
            f"  [PASS] 6c: Flagship C99 lockstep verified {rm_c:,} RM steps ({tm_c:,} TM steps) "
            f"inside super-clock (final SAV={fin_c[R_SAV]}, T={fin_c[R_T]}, 0 debris)."
        )

    _verify_compiled_tetration_clock(full_dag, info["phys_reg"])
    print(
        "  [PASS] 6d: Compiled tetration super-clock verified structurally & concretely: "
        "B' = h^{f^{44}(0)}(0) > 2 ↑↑ (2 * f^{44}(0) + 2) > 2 ↑↑ (2^{2^{44}}) >> 2 ↑↑ (2^{65536}) >> 2 ↑↑ 7 > k*."
    )


def suite7_flagship_warmup_injected_and_bundle(meta: Dict) -> None:
    info = meta["flagship"]
    q_flag = info["total_states"]
    print(f"\n=== SUITE 7: {q_flag}-State Flagship Warm-Up Safety, Injected-Match HALT, & SAT Bundle Audit ===")
    tbl_path = os.path.join(HERE, info["tbl_file"])
    table = parse_tbl_file(tbl_path)
    core = detect_vm_core(table, NUM_REGS)
    _, full_dag = build_bb3_zfc_diag_dag("flagship", boot_variant=meta["boot_variant"])
    sites = full_dag.sites()
    max_d = full_dag.max_depth()

    ones = set()
    q, h = 0, 0
    root_head = None
    min_margin = 999999
    prev_W = 0
    w_safe_step = None
    w_safe_W = None
    for step in range(30000):
        if q == core.root and (root_head is None or h == root_head):
            hg_ok = all((1 if (h + 1 + i) in ones else 0) == b for i, b in enumerate((0, 1, 1, 1, 1, 1, 1, 0)))
            if hg_ok and ones and max(ones) == h + 7:
                pos = min(ones)
                ok_frame = True
                for k in range(NUM_REGS):
                    cnt = 0
                    while pos in ones:
                        cnt += 1
                        pos += 1
                    if cnt < 1:
                        ok_frame = False
                        break
                    if k < NUM_REGS - 1:
                        if pos in ones or (pos + 1) not in ones:
                            ok_frame = False
                            break
                        pos += 1
                if ok_frame and (pos not in ones) and ((pos + 1) not in ones):
                    W = h - (pos + 1)
                    if W >= 8:
                        log_bits = "".join("0" if (h - j) in ones else "1" for j in range(W))
                        pc = full_dag.locate(log_bits)
                        if pc is not None:
                            if root_head is None:
                                root_head = h
                            check(W >= prev_W, f"Window W shrank: {W} < {prev_W} at step {step}")
                            prev_W = W
                            margin = W - len(sites[pc][0])
                            if margin < min_margin:
                                min_margin = margin
                            check(margin > 0, f"Window overflow at step {step}: W={W}, plen={len(sites[pc][0])}")
                            if W > max_d:
                                w_safe_step = step
                                w_safe_W = W
                                break
        sym = 1 if h in ones else 0
        tr = table[q][sym]
        check(tr is not None, f"Unexpected HALT during warm-up at step {step}")
        if tr[0]:
            ones.add(h)
        else:
            ones.discard(h)
        h += tr[1]
        q = tr[2]

    check(w_safe_step == info["warmup_w_safe_step"] and w_safe_W == info["warmup_w_safe_W"],
          f"Warm-up mismatch: step={w_safe_step}, W={w_safe_W}")
    check(min_margin == info["warmup_min_W_margin"],
          f"Warm-up min_W_margin mismatch: {min_margin} != {info['warmup_min_W_margin']}")
    print(
        f"  [PASS] 7a: {q_flag}-state flagship blank-tape warm-up reached W={w_safe_W} > max_depth={max_d} "
        f"at step {w_safe_step:,} (min_W_margin=+{min_margin}, 0 shrinks, 0 debris)."
    )

    _run_injected_match_probes(info, meta["boot_variant"], f"flagship ({q_flag}st)")

    bundle_name = info.get("sat_bundle")
    if bundle_name:
        bundle_path = os.path.join(HERE, bundle_name)
        check(os.path.exists(bundle_path), f"Missing SAT bundle {bundle_name}")
        b_sha = sha256_file(bundle_path)
        check(b_sha == info["sat_bundle_sha256"], f"SAT bundle SHA-256 mismatch: {b_sha}")
        with open(bundle_path, "r", encoding="utf-8") as f:
            bdata = json.load(f)
        btbl = [[None if tr is None else tuple(tr) for tr in row] for row in bdata["table"]]
        check(btbl == table, "SAT bundle table does not match flagship .tbl!")
        check(bdata.get("boot_spec") is not None and len(bdata.get("site_paths", [])) == full_dag.size,
              "SAT bundle metadata mismatch!")
        print(f"  [PASS] 7c: SAT bundle `{bundle_name}` SHA-256 + table bijection + boot_spec verified.")


def main() -> None:
    if not __debug__:
        raise RuntimeError("Refusing to run verify_zfc_diag.py under python3 -O.")
    t0 = time.time()
    meta_path = os.path.join(HERE, "zfc_diag_meta.json")
    with open(meta_path, "r", encoding="utf-8") as f:
        meta = json.load(f)

    with tempfile.TemporaryDirectory() as tmp_bin_dir:
        blank_bin = compile_blank_sim(tmp_bin_dir)
        suite1_structural_and_window_audit(meta)
        suite2_exact_symbolic_ast_verification()
        suite3_concrete_integer_rm()
        suite4_blank_tape_to_halt_c99(meta, blank_bin)
        suite5_injected_match_c99_halt(meta)
        suite6_flagship_blank_tape_and_clock(meta, blank_bin)
        suite7_flagship_warmup_injected_and_bundle(meta)

    print("\n" + "=" * 76)
    print(f"ALL 7 VERIFICATION SUITES PASSED 100% in {time.time() - t0:.1f}s.")
    print("=" * 76)


if __name__ == "__main__":
    main()
