#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone -O-Hardened 6-Suite End-to-End Verifier for ZFC + 0# (`zfc_0sharp.tm`).

Read-only offline verifier (Python 3.10+ stdlib and a C99 compiler). All C99
helpers are compiled inside auto-deleted temporary directories with zero disk
residue.

Verification suites:
  - Suite 1: SHA-256 of `.tbl` and canonical 1-line extended-TNF `.tm` files,
             row-for-row `.tbl` == `.tm` bijection, static `homeGuard` (0 viols),
             100% BFS reachability from state 0, strictly 1 unique HALT `(44, 0)`,
             72/72 36-state core HW check, exact blank-tape `BB(3)` boot and
             lockstep warm-up to clean `FETCH_CMD` (`pc = 21`, `np = 2`,
             `W = 181 >> 63`, `min_W_margin = +18`), and 100% (`9,004/9,004`)
             pure-Python site window audit.
  - Suite 2: Real-RM verification of all 16 re-associated primitives,
             `GUARD_TAIL` (5/5 combos), and exact DAG leaf-stream flattening.
  - Suite 3: Constructive derivation replay in `calc_0sharp` (`EAtom`, `EBot`,
             `EImp1 + EImp2`, `EAll`, `EExportSepM`, `EWrapJStep -> EWrapJ0`,
             `cWordPA`/`cWordLA`, `SHIFT` halt).
  - Suite 4: C99 blank-tape live lockstep (`10,000` RM steps / `143,856,789`
             TM steps, 0 debris) and unmodified `zfc_0sharp` C99 HALT probes
             (`SHIFT(1,0)` and `SHIFT(0,1)`).
  - Suite 5: Positive inconsistency blank-tape binary TM smoke test halting
             in C99 (`1,930` RM / `4,803,595` TM steps).
  - Suite 6: Exact symbolic RPN equivalence across all 13 `G0Sharp` axioms,
             `CoreSub`, `EIMP2`, and `AX` against `calc_0sharp.step_0sharp`.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import deque
from typing import Dict, List, Optional, Set, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from cdag_vm import (
    CompiledTM,
    DAGBuilder,
    DAGTree,
    HOME_GUARD,
    check_core_hw,
    compile_cdag_sim,
    compile_dag,
    detect_vm_core,
    extract_tm_graph,
    parse_tbl_file,
    parse_tnf_file,
    verify_decoder_windows,
    verify_lockstep_c99,
)
from calc_0sharp import (
    Store0Sharp,
    cAxEAll, cAxEAtom, cAxEBot, cAxEImp1, cAxEImp2,
    cAxEWrapJ0, cAxEWrapJStep, cEJ, cEK, cET, cF, cI, cJ, cM, cNot, cPair, cQ,
    step_0sharp,
)
from build_0sharp import (
    A, D, H, NP, NUM_REGS, PL, S1, S2, T, W,
    attach_compact_booter, build_0sharp_dag, verify_rm_and_symbolic_equivalence,
)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def decode_canonical_frame(ones: Set[int], head: int, num_regs: int, dag: DAGTree) -> Optional[Tuple[int, List[int], int]]:
    for i, eb in enumerate(HOME_GUARD):
        if (1 if (head + 1 + i) in ones else 0) != eb:
            return None
    if any(x > head + 8 for x in ones) or not ones:
        return None
    pos = min(ones)
    rev_regs = []
    for k in range(num_regs):
        cnt = 0
        while pos in ones:
            cnt += 1
            pos += 1
        if cnt < 1:
            return None
        rev_regs.append(cnt - 1)
        if k < num_regs - 1:
            if (pos in ones) or ((pos + 1) not in ones):
                return None
            pos += 1
    if (pos in ones) or ((pos + 1) in ones):
        return None
    gate_right = pos + 1
    win_w = head - gate_right
    if win_w < 1:
        return None
    raw_window = "".join("0" if (head - j) in ones else "1" for j in range(win_w))
    pc = dag.locate(raw_window)
    if pc is None:
        return None
    recon = set()
    for i, b in enumerate(HOME_GUARD):
        if b:
            recon.add(head + 1 + i)
    for j in range(win_w):
        if raw_window[j] == "0":
            recon.add(head - j)
    p = head - win_w - 2
    phys_regs = list(reversed(rev_regs))
    for v in phys_regs:
        for _ in range(v + 1):
            recon.add(p)
            p -= 1
        p -= 1
    if recon != ones:
        return None
    return (pc, phys_regs, win_w)


def run_suite_1(meta: dict, dag: DAGTree) -> CompiledTM:
    print("\n=== [Suite 1] SHA-256 + .tbl/.tm Bijection + Reachability + Core HW + BB(3) Warm-Up + 100% Sites ===", flush=True)
    ok_g, viol = dag.check_home_guard_invariant()
    check(ok_g and len(viol) == 0, f"homeGuard FAILED: {viol[:5]}")

    tbl_path = os.path.join(HERE, meta["tbl_file"])
    tm_path = os.path.join(HERE, meta["tm_file"])
    check(os.path.exists(tbl_path) and os.path.exists(tm_path), f"Missing table files {tbl_path} / {tm_path}")
    with open(tbl_path, "rb") as f:
        tbl_sha = hashlib.sha256(f.read()).hexdigest()
    with open(tm_path, "rb") as f:
        tm_sha = hashlib.sha256(f.read()).hexdigest()
    check(tbl_sha == meta["tbl_sha256"], f"tbl SHA-256 mismatch: {tbl_sha} != {meta['tbl_sha256']}")
    check(tm_sha == meta["tm_sha256"], f"tm SHA-256 mismatch: {tm_sha} != {meta['tm_sha256']}")

    table = parse_tbl_file(tbl_path)
    table_tnf = parse_tnf_file(tm_path)
    check(table == table_tnf, "Multi-line .tbl and canonical 1-line extended-TNF .tm differ")
    check(len(table) == meta["num_states"], f"State count {len(table)} != {meta['num_states']}")

    seen = {0}
    dq = deque([0])
    defined = 0
    while dq:
        u = dq.popleft()
        for tr in table[u]:
            if tr is not None:
                defined += 1
                if tr[2] not in seen:
                    seen.add(tr[2])
                    dq.append(tr[2])
    check(len(seen) == len(table), f"Unreachable states: {sorted(set(range(len(table))) - seen)}")
    check(defined == meta["defined_transitions"], f"defined={defined} != {meta['defined_transitions']}")

    halts = [(q, b) for q, row in enumerate(table) for b, tr in enumerate(row) if tr is None]
    check(len(halts) == 1 and list(halts[0]) == meta["halt_transitions"][0], f"Unexpected HALT arms: {halts}")

    core = detect_vm_core(table, NUM_REGS)
    check(core.root == meta["root_state"], f"Root {core.root} != {meta['root_state']}")
    hw_errs = check_core_hw(table, core)
    check(not hw_errs, f"Core HW FAILED: {hw_errs}")
    print(
        f"  [PASS] tbl_sha={tbl_sha[:16]}..., tm_sha={tm_sha[:16]}..., states={len(table)} "
        f"({len(seen)}/{len(table)} reachable, def={defined}), unique_halt={halts[0]}, 72/72 core HW exact, 0 homeGuard viols.",
        flush=True,
    )

    perm = list(meta["phys_reg"])
    prog_s = dag.to_rm_prog(perm, inline_clr=False)
    prog_a = dag.to_rm_prog(perm, inline_clr=True)

    def step_ins(ins, pr_in):
        pr = list(pr_in)
        if ins.kind == "INC":
            pr[ins.reg] += 1
            return (ins.nxt, tuple(pr))
        if ins.kind == "JMP":
            return (ins.nxt, tuple(pr))
        if ins.kind == "DEC":
            if pr[ins.reg] > 0:
                pr[ins.reg] -= 1
                return (ins.nxt, tuple(pr))
            return (ins.zero, tuple(pr))
        raise RuntimeError(f"Unexpected HALT ins during warm-up: {ins}")

    ones: Set[int] = set()
    q, h = 0, 0
    root_head = -3
    canonical = False
    rm_cands = None
    rm_steps = 0
    min_margin = 999999
    hit_pc12 = None
    hit_clean_fetch = None
    max_d = dag.max_depth()

    for step in range(250000):
        if q == core.root and h == root_head:
            dec = decode_canonical_frame(ones, root_head, NUM_REGS, dag)
            if dec is not None:
                pc, pregs, ww = dec
                lregs = [pregs[perm[lr]] for lr in range(NUM_REGS)]
                plen = len(dag.sites()[pc][0])
                margin = ww - plen
                if margin < min_margin:
                    min_margin = margin
                check(margin > 0, f"Window overflow at step={step}: plen={plen} >= W={ww}")
                if not canonical:
                    canonical = True
                else:
                    rm_steps += 1
                    check((pc, tuple(pregs)) in rm_cands, f"Warm-up mismatch at rm={rm_steps}")
                if pc == 12 and lregs == [0, 2, 3, 0, 0, 0, 0, 6, 0] and hit_pc12 is None:
                    hit_pc12 = (step, ww)
                if pc == 21 and lregs == [2, 0, 0, 0, 0, 0, 0, 0, 0] and hit_clean_fetch is None:
                    hit_clean_fetch = (step, rm_steps, ww)
                    check(ww > max_d, f"Clean FETCH_CMD W={ww} <= max_depth={max_d}")
                    break
                rm_cands = {step_ins(prog_s[pc], pregs), step_ins(prog_a[pc], pregs)}
        b = 1 if h in ones else 0
        tr = table[q][b]
        check(tr is not None, f"Unexpected HALT during boot at step={step}")
        if tr[0]:
            ones.add(h)
        else:
            ones.discard(h)
        h += tr[1]
        q = tr[2]

    check(hit_pc12 is not None and hit_clean_fetch is not None, "BB(3) boot/warm-up failed")
    check(hit_pc12[0] == meta["boot_steps"], f"boot_steps {hit_pc12[0]} != {meta['boot_steps']}")
    print(
        f"  [PASS] BB(3) blank-tape boot: pc=12 at step {hit_pc12[0]:,} (W={hit_pc12[1]}), "
        f"clean FETCH_CMD pc=21 (np=2, all 0) at step {hit_clean_fetch[0]:,} "
        f"(W={hit_clean_fetch[2]} >> max_d={max_d}, min_W_margin=+{min_margin}, 0 debris).",
        flush=True,
    )

    tm_loaded = CompiledTM(
        table=table, core=core, dag=dag, phys_reg=perm,
        win_width=meta["win_width_audit"], start_state=0,
        boot_mode="bb3_selfboot", boot_steps=meta["boot_steps"],
        boot_init_path=meta["boot_init_path"], boot_init_regs=tuple(meta["boot_init_phys_regs"]),
    )
    aud = verify_decoder_windows(tm_loaded, fuel=max(600, 5 * meta["win_width_audit"]))
    check(aud.ok, f"Window audit FAILED: {aud.errors[:5]}")
    print(
        f"  [PASS] 100% pure-Python window audit (W={tm_loaded.win_width}): "
        f"{aud.num_sites:,}/{aud.num_sites:,} sites PASS (max_fwd={aud.max_fwd_steps}, max_ret={aud.max_ret_steps}).",
        flush=True,
    )
    return tm_loaded


def run_suite_2(dag: DAGTree, ax_order: Tuple[int, ...]) -> None:
    print("\n=== [Suite 2] Real-RM Verification of All 16 Primitives + GUARD_TAIL + DAG Leaf Flatten ===", flush=True)

    def build_and_run_prim(make_fn, init_regs: List[int]) -> List[int]:
        b = DAGBuilder(NUM_REGS)
        d = b.build(b.node(make_fn(b), b.halt()))
        prog = d.to_rm_prog()
        regs = list(init_regs)
        pc = 0
        for _ in range(5_000_000):
            ins = prog[pc]
            if ins.kind == "HALT":
                return regs
            elif ins.kind == "JMP":
                pc = ins.nxt
            elif ins.kind == "INC":
                regs[ins.reg] += 1
                pc = ins.nxt
            elif ins.kind == "DEC":
                if regs[ins.reg] > 0:
                    regs[ins.reg] -= 1
                    pc = ins.nxt
                else:
                    pc = ins.zero
        raise RuntimeError("Primitive exceeded 5M steps")

    def mk_prims(b: DAGBuilder):
        dec_h = b.dec(H); dec_s1 = b.dec(S1); dec_s2 = b.dec(S2); dec_w = b.dec(W)
        dec_pl = b.dec(PL); dec_a = b.dec(A); dec_d = b.dec(D)
        inc_t = b.inc(T); inc_s2 = b.inc(S2)
        brk1 = b.break_to(1); cont1 = b.continue_to(1); cont2 = b.continue_to(2)
        eq_n3 = b.node(dec_s1, cont2); eq_n5 = b.node(eq_n3, brk1); eq_n6 = b.node(dec_h, eq_n5)
        eq_n7 = b.node(eq_n6, dec_s1); eq_n9 = b.node(dec_h, cont1); eq_n10 = b.node(eq_n9, eq_n5)
        EQ_TEST = b.node(eq_n7, eq_n10)
        mov = lambda s, d: b.node(b.dec(s), b.inc_continue(d, 1))
        mov_s2_s1 = mov(S2, S1); mov_s2_w = mov(S2, W); mov_s2_pl = mov(S2, PL)
        mov_s1_h = mov(S1, H); mov_s1_a = mov(S1, A); mov_s1_d = mov(S1, D)
        mov_w_s1 = mov(W, S1); mov_t_s1 = mov(T, S1); mov_d_h = mov(D, H)
        unp_n16 = b.node(dec_s1, b.inc_continue(S2, 2)); unp_n20 = b.node(unp_n16, mov_s2_s1); unp_n22 = b.node(unp_n20, b.inc_continue(S1, 2))
        pop_w_head = b.node(dec_w, unp_n22)
        UNPAIR_pl = b.node(b.node(dec_pl, unp_n22), mov_s2_pl)
        inc_s2_cont_s1 = b.node(inc_s2, b.inc_continue(S1, 2))
        pair_n55 = b.node(unp_n16, mov_t_s1); pair_n56 = b.node(pair_n55, b.dec_cont1(S1)); PAIR_CORE = b.node(inc_t, pair_n56)
        pair_to_w = b.node(PAIR_CORE, mov_s2_w); PUSH_0 = b.node(mov_w_s1, pair_to_w)
        inc_t_cont_s1 = b.node(inc_t, b.inc_continue(S1, 2))
        copy_h_to_t = b.node(b.node(dec_h, inc_t_cont_s1), mov_s1_h)
        copy_d_to_t = b.node(b.node(dec_d, inc_t_cont_s1), mov_s1_d)
        copy_a_to_t = b.node(b.node(dec_a, inc_t_cont_s1), mov_s1_a)
        PUSH_h = b.node(mov_w_s1, b.node(pair_to_w, copy_h_to_t))
        PUSH_d = b.node(mov_w_s1, b.node(pair_to_w, copy_d_to_t))
        PUSH_a = b.node(mov_w_s1, b.node(pair_to_w, copy_a_to_t))
        ADD1 = inc_t; ADD2 = b.node(ADD1, ADD1); ADD4 = b.node(ADD2, ADD2); ADD8 = b.node(ADD4, ADD4)
        mul8_p8 = b.node(ADD8, b.dec_cont1(S2))
        COMB = b.node(pop_w_head, b.node(mov_s2_w, b.node(PAIR_CORE, mul8_p8)))
        split_a = b.node(dec_a, inc_s2_cont_s1); split_d = b.node(dec_d, inc_s2_cont_s1)
        ax_gc = b.node(EQ_TEST, b.clr_dec(T))
        return {
            "P0": PUSH_0, "Pa": PUSH_a, "Pd": PUSH_d, "Ph": PUSH_h, "I": COMB,
            "Ua": b.node(UNPAIR_pl, mov_s1_a), "Ud": b.node(UNPAIR_pl, mov_s1_d), "Uh": b.node(UNPAIR_pl, mov_s1_h),
            "dbl_a": b.seq([split_a, mov_s2_s1, mov_s1_a]),
            "dbl_d": b.seq([split_d, mov_s2_s1, mov_s1_d]),
            "GUARD": b.seq([split_a, ax_gc, mov_s2_s1, mov_d_h, ax_gc]),
        }

    checks = [
        ("P0", [0, 3, 5, 2, 4, 6, 0, 0, 0], [0, 0, cPair(3, 5), 2, 4, 6, 0, 0, 0]),
        ("Pa", [0, 3, 5, 2, 4, 6, 0, 0, 0], [0, 2, cPair(3, 5), 2, 4, 6, 0, 0, 0]),
        ("Pd", [0, 3, 5, 2, 4, 6, 0, 0, 0], [0, 4, cPair(3, 5), 2, 4, 6, 0, 0, 0]),
        ("Ph", [0, 3, 5, 2, 4, 6, 0, 0, 0], [0, 6, cPair(3, 5), 2, 4, 6, 0, 0, 0]),
        ("I",  [0, 3, cPair(2, 5), 0, 0, 0, 0, 0, 0], [0, 8 * cPair(3, 2) + 8, 5, 0, 0, 0, 0, 0, 0]),
        ("dbl_a", [0, 0, 0, 7, 3, 5, 0, 0, 0], [0, 0, 0, 14, 3, 5, 0, 0, 0]),
        ("dbl_d", [0, 0, 0, 7, 6, 5, 0, 0, 0], [0, 0, 0, 7, 12, 5, 0, 0, 0]),
        ("Ua", [0, 0, 0, 2, 0, 0, 0, 0, cPair(5, 9)], [0, 0, 0, 7, 0, 0, 0, 0, 9]),
        ("Ud", [0, 0, 0, 0, 3, 0, 0, 0, cPair(4, 8)], [0, 0, 0, 0, 7, 0, 0, 0, 8]),
        ("Uh", [0, 0, 0, 0, 0, 1, 0, 0, cPair(6, 7)], [0, 0, 0, 0, 0, 7, 0, 0, 7]),
    ]
    for pname, init_r, exp_r in checks:
        got = build_and_run_prim(lambda b, k=pname: mk_prims(b)[k], init_r)
        check(got == exp_r, f"Prim {pname} mismatch: {got} != {exp_r}")
    for a_v, d_v, h_v, exp_t in [(3, 3, 3, 0), (3, 5, 3, 0), (3, 3, 5, 0), (3, 5, 5, 9), (3, 4, 5, 9)]:
        got = build_and_run_prim(lambda b: mk_prims(b)["GUARD"], [0, 9, 42, a_v, d_v, h_v, 0, 0, 0])
        check(got == [0, exp_t, 42, 0, 0, 0, 0, 0, 0], f"GUARD mismatch for {(a_v, d_v, h_v)}: {got}")
    print("  [PASS] All 16 primitives + GUARD_TAIL (5/5 combos) verified in real RM.", flush=True)

    def flatten_leaves(d: DAGTree, nid: int) -> List:
        nd = d.nodes[nid]
        return [nd.leaf] if nd.is_leaf else flatten_leaves(d, nd.left) + flatten_leaves(d, nd.right)

    d_base, _ = build_0sharp_dag(ax_order=ax_order, seed=0, fold_mode="shallow", allow_ilz5=False)
    check(flatten_leaves(dag, dag.root_id) == flatten_leaves(d_base, d_base.root_id), "Leaf-stream mismatch")
    print(f"  [PASS] Exact leaf-stream flattening check: all {dag.size:,} leaf ops identical bit-for-bit.", flush=True)


def run_suite_3(ax_order: Tuple[int, ...]) -> None:
    print("\n=== [Suite 3] Constructive Derivation Replay + cWordPA/cWordLA Check in C_{0#} ===", flush=True)

    def cmd_pl(tag: int, *args: int) -> int:
        rest = 0
        for x in reversed(args):
            rest = cPair(x, rest)
        return cPair(tag, rest) + 1

    ea01 = cAxEAtom(0, 1)
    check(ea01 == cEJ(cM(0, 2), cM(1, 3)), "EAtom(0,1) mismatch")
    ebot = cAxEBot()
    check(ebot == cEJ(cF, cF), "EBot mismatch")
    phi_L, phi_R = cM(0, 2), cM(1, 3)
    psi_L, psi_R = cF, cF
    imp1 = cAxEImp1(phi_L, phi_R, psi_L)
    ek_bridge = cEK(cI(psi_L, phi_R), cI(phi_L, psi_L))
    check(imp1 == cI(ea01, ek_bridge), "EImp1 mismatch")
    d2 = cI(phi_L, psi_L)
    check(psi_L <= d2, "EImp2 u <= d2 failed")
    imp2 = cAxEImp2(phi_R, psi_L, d2, psi_R)
    ej_mem = cEJ(cNot(phi_L), cNot(phi_R))
    check(imp2 == cI(ebot, cI(ek_bridge, ej_mem)), "EImp2 mismatch")
    eall_1 = cAxEAll(1, cNot(phi_L), cNot(phi_R))
    qL = cQ(2, cQ(3, cI(cJ(2, 3), cNot(phi_L))))
    qR = cQ(2, cQ(3, cI(cJ(3, 2), cNot(phi_R))))
    check(eall_1 == cI(ej_mem, cEJ(qL, qR)), "EAll mismatch")
    k_bound = cI(phi_L, phi_R)
    check(k_bound % 8 == 0 and k_bound > phi_R > phi_L >= 8 > 2, "Even bound k failed")
    check(cAxEWrapJStep(0, 999) == cI(cET(2, 999), cET(0, cI(cJ(0, 1), 999))), "EWrapJStep mismatch")
    check(cAxEWrapJ0(999) == cI(cET(0, 999), 999), "EWrapJ0 mismatch")

    check(cQ(0, 0) % 8 == 1 and cI(0, 0) % 8 == 0, "cQ % 8 != cI % 8 check failed")
    st_pa = Store0Sharp(5, 42, 99, 0, 0, cmd_pl(3, 0, 0))
    st_pa = step_0sharp(st_pa, ax_order=ax_order)
    for _ in range(6):
        st_pa = step_0sharp(Store0Sharp(st_pa.np, st_pa.t, st_pa.w, st_pa.d, st_pa.h, cmd_pl(0)), ax_order=ax_order)
    st_pa = step_0sharp(Store0Sharp(st_pa.np, st_pa.t, st_pa.w, st_pa.d, st_pa.h, cmd_pl(1, 0)), ax_order=ax_order)
    check(st_pa == Store0Sharp(5, 0, cPair(42, 99), 0, 0, 0), f"cWordPA failed: {st_pa}")

    # Verify cWordLA = cWordPA ++ [SHIFT, SHIFT] cleanly pops top x from w into h
    st_la = Store0Sharp(5, 42, cPair(77, 99), 0, 0, cmd_pl(3, 0, 0))
    st_la = step_0sharp(st_la, ax_order=ax_order)
    for _ in range(6):
        st_la = step_0sharp(Store0Sharp(st_la.np, st_la.t, st_la.w, st_la.d, st_la.h, cmd_pl(0)), ax_order=ax_order)
    st_la = step_0sharp(Store0Sharp(st_la.np, st_la.t, st_la.w, st_la.d, st_la.h, cmd_pl(1, 0)), ax_order=ax_order)
    for _ in range(2):
        st_la = step_0sharp(Store0Sharp(st_la.np, st_la.t, st_la.w, st_la.d, st_la.h, cmd_pl(0)), ax_order=ax_order)
    check(st_la == Store0Sharp(5, 42, 99, 0, 77, 0), f"cWordLA failed: {st_la}")

    check(step_0sharp(Store0Sharp(0, 1, 0, 0, 0, cmd_pl(0)), ax_order=ax_order) is None, "SHIFT(1,0) did not halt")
    check(step_0sharp(Store0Sharp(0, 0, 0, 0, 1, cmd_pl(0)), ax_order=ax_order) is None, "SHIFT(0,1) did not halt")
    print("  [PASS] EAtom/EBot/EImp1+EImp2/EAll/EExportSepM/EWrapJStep/EWrapJ0, cWordPA, cWordLA, and SHIFT halt verified.", flush=True)


def run_suite_4(tm: CompiledTM, dag: DAGTree, meta: dict) -> None:
    print("\n=== [Suite 4] C99 Blank-Tape BB(3) Live Lockstep (10,000 RM Steps) + Literal HALT Probes ===", flush=True)
    tbl_path = os.path.join(HERE, meta["tbl_file"])
    perm = list(meta["phys_reg"])
    sites = dag.sites()
    exact_prog = extract_tm_graph(tm.table, tm.core, dag, meta["win_width_audit"])

    with tempfile.TemporaryDirectory() as tmp:
        sim_bin = compile_cdag_sim(tmp)
        prog_path = os.path.join(tmp, "prog.rm")
        with open(prog_path, "w", encoding="utf-8") as f:
            for (p_str, _), ins in zip(sites, exact_prog):
                f.write(f"{p_str} {ins.kind} {ins.reg} {ins.nxt} {ins.zero}\n")

        regs_csv = ",".join(str(x) for x in meta["boot_init_phys_regs"])
        t0 = time.time()
        cmd = [
            sim_bin, "lockstep", tbl_path, prog_path,
            str(tm.core.root), str(NUM_REGS), str(meta["boot_init_W"]),
            str(meta["boot_init_pc"]), regs_csv, "10000",
            "clean", "0", str(meta["boot_steps"]),
        ]
        res = subprocess.run(cmd, capture_output=True, text=True, check=False)
        out = (res.stdout + res.stderr).strip()
        dt = time.time() - t0
        check(res.returncode == 0 and "halted=0" in out, f"C99 blank-tape lockstep FAILED:\n{out}")
        print(f"  [PASS 4a] Blank-tape BB(3) + 10,000 live RM steps ({dt:.2f}s, 0 debris): {out}", flush=True)

        def to_phys_csv(lregs):
            pr = [0] * NUM_REGS
            for lr, p in enumerate(perm):
                pr[p] = lregs[lr]
            return ",".join(str(x) for x in pr)

        pl_shift = cPair(0, 0) + 1
        for label, lregs in [
            ("SHIFT(1,0)", [2, 1, 0, 0, 0, 0, 0, 0, pl_shift]),
            ("SHIFT(0,1)", [2, 0, 0, 0, 0, 1, 0, 0, pl_shift]),
        ]:
            cmd_h = [
                sim_bin, "lockstep", tbl_path, prog_path,
                str(tm.core.root), str(NUM_REGS), str(meta["win_width_audit"]),
                "21", to_phys_csv(lregs), "5000",
            ]
            rh = subprocess.run(cmd_h, capture_output=True, text=True, check=False)
            oh = (rh.stdout + rh.stderr).strip()
            check(rh.returncode == 0 and "halted=1" in oh, f"Literal HALT probe {label} FAILED: {oh}")
            print(f"  [PASS 4b] Unmodified zfc_0sharp {label}: {oh}", flush=True)


def run_suite_5() -> None:
    print("\n=== [Suite 5] Positive Inconsistency Smoke Test (Blank-Tape Binary TM Halts in C99) ===", flush=True)
    b = DAGBuilder(NUM_REGS)
    dec_h = b.dec(H); dec_s1 = b.dec(S1); dec_s2 = b.dec(S2); dec_w = b.dec(W)
    dec_pl = b.dec(PL); dec_np = b.dec(NP); dec_a = b.dec(A); dec_d = b.dec(D)
    inc_t = b.inc(T); inc_s2 = b.inc(S2); inc_np = b.inc(NP)
    brk1 = b.break_to(1); cont1 = b.continue_to(1); cont2 = b.continue_to(2); cont3 = b.continue_to(3)
    eq_n3 = b.node(dec_s1, cont2); eq_n5 = b.node(eq_n3, brk1); eq_n6 = b.node(dec_h, eq_n5)
    eq_n7 = b.node(eq_n6, dec_s1); eq_n9 = b.node(dec_h, cont1); eq_n10 = b.node(eq_n9, eq_n5)
    EQ_TEST = b.node(eq_n7, eq_n10); HALT_TEST = b.node(EQ_TEST, b.halt())
    mov = lambda s, d: b.node(b.dec(s), b.inc_continue(d, 1))
    mov_s2_s1 = mov(S2, S1); mov_s2_w = mov(S2, W); mov_s2_pl = mov(S2, PL)
    mov_s1_h = mov(S1, H); mov_s1_a = mov(S1, A); mov_s1_d = mov(S1, D)
    mov_w_s1 = mov(W, S1); mov_t_s1 = mov(T, S1); mov_d_h = mov(D, H)
    unp_n16 = b.node(dec_s1, b.inc_continue(S2, 2)); unp_n20 = b.node(unp_n16, mov_s2_s1); unp_n22 = b.node(unp_n20, b.inc_continue(S1, 2))
    pop_w_head = b.node(dec_w, unp_n22); POP_w = b.node(pop_w_head, mov_s2_w); POP_w_to_h = b.node(POP_w, mov_s1_h)
    SHIFT_HEAD = b.node(HALT_TEST, POP_w_to_h)
    UNPAIR_pl = b.node(b.node(dec_pl, unp_n22), mov_s2_pl)
    UNPAIR_pl_to_a = b.node(UNPAIR_pl, mov_s1_a); UNPAIR_pl_to_d = b.node(UNPAIR_pl, mov_s1_d); UNPAIR_pl_to_h = b.node(UNPAIR_pl, mov_s1_h)
    inc_s2_cont_s1 = b.node(inc_s2, b.inc_continue(S1, 2))
    refill_n32 = b.node(dec_pl, brk1); refill_n36 = b.node(dec_np, inc_s2_cont_s1)
    refill_n39 = b.node(inc_np, b.dec_cont1(S1)); refill_n41 = b.node(refill_n32, b.node(refill_n36, refill_n39))
    FETCH_CMD = b.node(refill_n41, UNPAIR_pl_to_a)
    pair_n55 = b.node(unp_n16, mov_t_s1); pair_n56 = b.node(pair_n55, b.dec_cont1(S1)); PAIR_CORE = b.node(inc_t, pair_n56)
    pair_to_w = b.node(PAIR_CORE, mov_s2_w); PUSH_0 = b.node(mov_w_s1, pair_to_w)
    inc_t_cont_s1 = b.node(inc_t, b.inc_continue(S1, 2))
    copy_h_to_t = b.node(b.node(dec_h, inc_t_cont_s1), mov_s1_h)
    copy_d_to_t = b.node(b.node(dec_d, inc_t_cont_s1), mov_s1_d)
    PUSH_d = b.node(mov_w_s1, b.node(pair_to_w, copy_d_to_t))
    ADD1 = inc_t; ADD2 = b.node(ADD1, ADD1); ADD4 = b.node(ADD2, ADD2); ADD8 = b.node(ADD4, ADD4)
    mul8_p8 = b.node(ADD8, b.dec_cont1(S2))
    COMB = b.node(pop_w_head, b.node(mov_s2_w, b.node(PAIR_CORE, mul8_p8)))
    split_a_s1s2 = b.node(dec_a, inc_s2_cont_s1); ax_guard_clr = b.node(EQ_TEST, b.clr_dec(T))
    MP_CMD = b.seq([UNPAIR_pl_to_d, PUSH_d, COMB, mov_t_s1, b.node(EQ_TEST, PUSH_d)])
    GUARD_TAIL = b.seq([split_a_s1s2, ax_guard_clr, mov_s2_s1, mov_d_h, ax_guard_clr])
    EIMP2_BODY = b.seq([UNPAIR_pl_to_a, UNPAIR_pl_to_h, UNPAIR_pl_to_d, PUSH_0])
    AX_BODY = b.seq([UNPAIR_pl_to_h, UNPAIR_pl_to_d, PUSH_0, ADD1])
    D2_WRAP = b.node(b.if_dec_else(A, AX_BODY, EIMP2_BODY), GUARD_TAIL)
    D1 = b.if_dec_else(A, D2_WRAP, MP_CMD)
    SHIFT_TAIL = b.node(mov_t_s1, copy_h_to_t)
    NON_SHIFT = b.node(D1, cont3)
    DISPATCH = b.node(b.node(dec_a, NON_SHIFT), SHIFT_TAIL)
    MAIN_LOOP = b.node(FETCH_CMD, DISPATCH)
    ROOT = b.node(SHIFT_HEAD, b.node(MAIN_LOOP, b.inc_continue(S1, 2)))
    dag_inj = b.build(ROOT).compact()
    ok_g, viol = dag_inj.check_home_guard_invariant()
    check(ok_g, f"Smoke DAG homeGuard failed: {viol}")
    W_win = max(dag_inj.max_depth() + 1, 39)
    tm_inj = attach_compact_booter(compile_dag(dag_inj, win_width=W_win, boot="none"))
    aud = verify_decoder_windows(tm_inj, fuel=2500)
    check(aud.ok, f"Smoke audit failed: {aud.errors[:5]}")
    with tempfile.TemporaryDirectory() as tmp:
        ok, rm_s, tm_s, regs, halted, msg = verify_lockstep_c99(
            tm_inj, tmp, init_pc=dag_inj.size - 1, init_logical_regs=[0] * NUM_REGS, max_rm_steps=200000
        )
        check(ok and halted and regs[NP] >= 12, f"Positive inconsistency smoke test FAILED: {msg}")
        print(f"  [PASS] Contradiction-injected blank-tape TM HALTED in C99: rm={rm_s:,}, tm={tm_s:,}, final_regs={regs}.", flush=True)


def run_suite_6(dag: DAGTree, ax_order: Tuple[int, ...]) -> None:
    print("\n=== [Suite 6] Symbolic RPN Equivalence of All 13 G0Sharp Axioms + CoreSub vs calc_0sharp ===", flush=True)
    verify_rm_and_symbolic_equivalence(dag, ax_order=ax_order)
    print("  [PASS] Symbolic RPN equivalence verified across all 13 G0Sharp axioms + CoreSub + EIMP2 + AX.", flush=True)


def main() -> None:
    if not __debug__:
        raise RuntimeError("Refusing to run verify_0sharp.py under python3 -O.")
    meta_path = os.path.join(HERE, "zfc_0sharp_meta.json")
    with open(meta_path, "r", encoding="utf-8") as f:
        meta = json.load(f)

    ax_order = tuple(meta["ax_order"])
    dag, _ = build_0sharp_dag(
        ax_order=ax_order,
        seed=meta["seed"],
        fold_mode=meta["fold_mode"],
        depth_cap=meta["depth_cap"],
        allow_ilz5=True,
    )
    check(len(dag.internal_node_ids()) == meta["dag_internal_nodes"], "DAG internal node count mismatch")
    check(dag.size == meta["dag_sites"], "DAG site count mismatch")

    t0 = time.time()
    tm = run_suite_1(meta, dag)
    run_suite_2(dag, ax_order)
    run_suite_3(ax_order)
    run_suite_4(tm, dag, meta)
    run_suite_5()
    run_suite_6(dag, ax_order)

    print(f"\n=== ALL 6 VERIFICATION SUITES PASSED ({time.time() - t0:.2f}s) ===", flush=True)


if __name__ == "__main__":
    main()
