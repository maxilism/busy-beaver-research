#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Standalone -O-Hardened 8-Suite Verifier for `reinhardt_nodc_con` (`287` states)
and `reinhardt_dc_con` (`336` states).

Read-only offline verifier (Python 3.10+ stdlib and a C99 compiler). All C99
helpers are compiled inside auto-deleted temporary directories with zero disk
residue.

Verification suites:
  - Suite 1: SHA-256 of `.tbl` and canonical 1-line extended-TNF `.tm` files,
             row-for-row `.tbl == .tm` bijection, 100% BFS reachability from
             state 0, strictly 1 unique HALT `(44, 0)`, 72/72 VM core HW check,
             and 0 static `homeGuard` violations.
  - Suite 2: Symbolic bytecode, verbatim ASTs, `V_3`/`V_4`, and adversarial
             countermodels parameterized by `g_order` and `dc_mode`.
  - Suite 3: Concrete RM execution of all 4 tags (`SHIFT`, `MP`, `tag=1`,
             `tag=3`) and `wrap_ge2(0,1,2)` with `s1 == s2 == 0` guard.
  - Suite 4: 100% exhaustive pure-Python site window audit (`6,228` / `8,362`).
  - Suite 5: C99 blank-tape `BB(3)` self-boot (`7,263` steps) + `10,000` live
             RM steps exact lockstep (`~149M` TM steps, 0 tape debris).
  - Suite 6: Unmodified literal C99 positive-HALT probes (`[MP(1), SHIFT]` and
             `SHIFT(1,0)`).
  - Suite 7: Exact-ZF171 Hilbert refutation compiler (including live
             `Pure + PElem2*` at `tag = 1` and `DC_chain` when enabled).
  - Suite 8: Blank-tape `BB(3)` warm-up window safety check from state `0` to
             clean `FETCH_CMD` (`pc = 21`, `np = 2`, `step = 71,879`,
             `W = 181 >> 40`, `min_W_margin = +18`, 0 shrinks, 0 debris).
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
from typing import List, Optional, Sequence, Set, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
PARENT = os.path.dirname(HERE)
for p in (PARENT, HERE):
    if p not in sys.path:
        sys.path.insert(0, p)

from cdag_vm import (
    CompiledTM,
    DAGPrim,
    DAGTree,
    HOME_GUARD,
    check_core_hw,
    compile_cdag_sim,
    detect_vm_core,
    parse_tbl_file,
    parse_tnf_file,
    verify_decoder_windows,
)
from build_reinhardt_dc import build_reinhardt_dc_dag, init_base_builder
from calculus_rdc_v8 import (
    cPair, cI_int, cQ_int, cP_int, run_calculus_self_tests,
)
from hilbert_smoke_compiler import run_all_killer_smoke_tests


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def write_rm_prog_file(dag: DAGTree, phys_reg: Sequence[int], path: str, inline_clr: bool = True) -> None:
    sites = dag.sites()
    prog = dag.to_rm_prog(phys_reg, inline_clr=inline_clr)
    with open(path, "w", encoding="utf-8") as f:
        for (p_str, _), ins in zip(sites, prog):
            f.write(f"{p_str} {ins.kind} {ins.reg} {ins.nxt} {ins.zero}\n")


def run_cdag_sim_lockstep(
    sim_bin: str,
    tbl_path: str,
    dag: DAGTree,
    phys_reg: Sequence[int],
    root_state: int,
    win_width: int,
    init_pc: int,
    init_logical_regs: Sequence[int],
    max_rm_steps: int,
    clean_boot: Optional[Tuple[int, int]] = None,
    inline_clr: bool = True,
) -> Tuple[bool, str]:
    with tempfile.TemporaryDirectory() as tmp:
        prog_path = os.path.join(tmp, "prog.rm")
        write_rm_prog_file(dag, phys_reg, prog_path, inline_clr=inline_clr)
        phys_regs = [0] * len(phys_reg)
        for lr, pr in enumerate(phys_reg):
            phys_regs[pr] = init_logical_regs[lr]
        regs_csv = ",".join(str(x) for x in phys_regs)
        cmd = [
            sim_bin, "lockstep", tbl_path, prog_path,
            str(root_state), str(len(phys_reg)), str(win_width),
            str(init_pc), regs_csv, str(max_rm_steps),
        ]
        if clean_boot is not None:
            cmd.extend(["clean", str(clean_boot[0]), str(clean_boot[1])])
        res = subprocess.run(cmd, capture_output=True, text=True, check=False)
        out = (res.stdout + res.stderr).strip()
        return (res.returncode == 0), out


def cWrapCmd4(tag: int, *args: int, tail: int = 0) -> int:
    if tag in (0, 1):
        return cPair(tag, tail)
    if tag == 2:
        (x,) = args
        return cPair(2, cPair(x, tail))
    a, x, y = tag - 3, args[0], args[1]
    return cPair(a + 3, cPair(y, cPair(x, tail)))


def cEncodeCmds4(cmds: Sequence[Tuple]) -> int:
    pl = 0
    for cmd in reversed(cmds):
        tag = cmd[0]
        if tag in (0, 1):
            pl = cWrapCmd4(tag, tail=pl) + 1
        elif tag == 2:
            pl = cWrapCmd4(2, cmd[1], tail=pl) + 1
        else:
            pl = cWrapCmd4(tag, cmd[1], cmd[2], tail=pl) + 1
    return pl


def run_rm_until(prog, pc: int, regs: List[int], stop_pcs: set, max_steps: int = 200000):
    regs = list(regs)
    for step in range(1, max_steps + 1):
        ins = prog[pc]
        if ins.kind == "HALT":
            return ("HALT", step, pc, regs)
        elif ins.kind == "INC":
            regs[ins.reg] += 1
            pc = ins.nxt
        elif ins.kind == "JMP":
            pc = ins.nxt
        elif ins.kind == "DEC":
            if regs[ins.reg] > 0:
                regs[ins.reg] -= 1
                pc = ins.nxt
            else:
                pc = ins.zero
        if pc in stop_pcs:
            return ("STOP", step, pc, regs)
    return ("TIMEOUT", max_steps, pc, regs)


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


def verify_all(meta_path: str) -> None:
    if not __debug__:
        raise RuntimeError("Refusing to run verify_reinhardt.py under python3 -O.")
    t_start = time.time()
    with open(meta_path, "r", encoding="utf-8") as f:
        meta = json.load(f)

    meta_dir = os.path.dirname(os.path.abspath(meta_path))
    tbl_path = os.path.join(meta_dir, meta["tbl_file"])
    tm_path = os.path.join(meta_dir, meta["tm_file"])

    with open(tbl_path, "rb") as f:
        tbl_sha = hashlib.sha256(f.read()).hexdigest()
    with open(tm_path, "rb") as f:
        tm_sha = hashlib.sha256(f.read()).hexdigest()
    check(tbl_sha == meta["tbl_sha256"], f"tbl SHA-256 mismatch: got {tbl_sha}, exp {meta['tbl_sha256']}")
    check(tm_sha == meta["tm_sha256"], f"tm SHA-256 mismatch: got {tm_sha}, exp {meta['tm_sha256']}")

    table = parse_tbl_file(tbl_path)
    table_tnf = parse_tnf_file(tm_path)
    check(table == table_tnf, "Multi-line .tbl and canonical 1-line extended-TNF .tm differ")

    dag, _ = build_reinhardt_dc_dag(
        dc_mode=meta["dc_mode"],
        g_order=meta["g_order"],
        use_a34j_1=meta["use_a34j_1"],
        combine_p=meta["combine_p"],
        seed=meta["trial"],
    )

    print("=" * 78)
    print(f"8-SUITE VERIFICATION (-O HARDENED): {meta['tm_file']}")
    print(f"Theory: {meta['theory']}  |  States: {len(table)}  |  Sites: {dag.size}  |  tbl_sha: {tbl_sha[:16]}...")
    print("=" * 78)

    # --- SUITE 1: Static homeGuard, Reachability, Unique Halt, Core HW ---
    print("\n[Suite 1] Static homeGuard, .tbl/.tm Bijection, 100% Reachability, Unique HALT & 36-State Core HW...")
    ok_hg, viols = dag.check_home_guard_invariant()
    check(ok_hg and len(viols) == 0, f"homeGuard violations: {viols[:5]}")
    check(len(table) == meta["total_states"], f"State count {len(table)} != {meta['total_states']}")
    check(dag.size == meta["num_sites"], f"Site count {dag.size} != {meta['num_sites']}")

    seen = {0}
    dq = deque([0])
    while dq:
        u = dq.popleft()
        for tr in table[u]:
            if tr is not None and tr[2] not in seen:
                seen.add(tr[2])
                dq.append(tr[2])
    check(len(seen) == len(table), f"Unreachable states: {sorted(set(range(len(table))) - seen)}")

    halt_arms = [(q, b) for q, row in enumerate(table) for b, tr in enumerate(row) if tr is None]
    check(len(halt_arms) == 1 and list(halt_arms[0]) == meta["unique_halt"], f"Unexpected HALT arms: {halt_arms}")
    defined = sum(1 for row in table for tr in row if tr is not None)
    check(defined == meta["defined_transitions"], f"defined={defined} != {meta['defined_transitions']}")
    core = detect_vm_core(table, 9)
    check(core.root == meta["root_state"], f"Core root {core.root} != {meta['root_state']}")
    hw_errs = check_core_hw(table, core)
    check(not hw_errs, f"Core HW errors: {hw_errs}")
    print(
        f"  PASS: states={len(table)} ({len(seen)}/{len(table)} reachable), defined={defined}, "
        f"unique_halt={halt_arms[0]}, 72/72 core HW exact, 0 homeGuard viols (.tbl == .tm)."
    )

    # --- SUITE 2: Symbolic Bytecode, Verbatim ASTs, V_3/V_4 & Countermodels ---
    print("\n[Suite 2] Symbolic Bytecode, Verbatim ASTs, V_3/V_4 & Adversarial Countermodels...")
    run_calculus_self_tests(g_order=meta["g_order"], dc_mode=meta["dc_mode"])

    # --- SUITE 3: Concrete RM Execution of All 4 Tags + wrap_ge2 (with s1==s2==0 guard) ---
    print("\n[Suite 3] Concrete RM Execution of All 4 Tags (with s1==s2==0 guard)...")
    prog = dag.to_rm_prog(inline_clr=True)
    pl_sh = cEncodeCmds4([(0,)])
    st, _, _, r = run_rm_until(prog, 21, [2, 5, cPair(11, 13), 0, 0, 7, 0, 0, pl_sh], {21})
    check(st == "STOP" and r[1] == 7 and r[5] == 11 and r[2] == 13 and r[8] == 0, f"SHIFT fail: {r}")
    st, _, _, r = run_rm_until(prog, 21, [2, 0, 0, 0, 0, 1, 0, 0, pl_sh], {21})
    check(st == "HALT", f"SHIFT halt fail: {st}")
    pl_mp_halt = cEncodeCmds4([(2, 1), (0,)])
    st, _, _, r = run_rm_until(prog, 21, [2, 2, 0, 0, 0, cI_int(2, 1), 0, 0, pl_mp_halt], {999999})
    check(st == "HALT", f"MP+SHIFT halt fail: {st}")
    pl_mp = cEncodeCmds4([(2, 1)])
    st, _, _, r = run_rm_until(prog, 21, [2, 2, 0, 0, 0, cI_int(2, 1) + 1, 0, 0, pl_mp], {21})
    check(st == "STOP" and r[1] == 0 and r[4] == 1 and r[5] == 0 and r[8] == 0, f"MP mismatch fail: {r}")

    pl_t1 = cEncodeCmds4([(1,)])
    regs_t1 = [2, 0, 0, 0, 1, 7, 0, 0, pl_t1]
    saw_cP10 = saw_w1 = False
    pc_t = 21
    for _ in range(500000):
        ins = prog[pc_t]
        if ins.kind == "INC":
            regs_t1[ins.reg] += 1
            pc_t = ins.nxt
        elif ins.kind == "JMP":
            pc_t = ins.nxt
        elif ins.kind == "DEC":
            if regs_t1[ins.reg] > 0:
                regs_t1[ins.reg] -= 1
                pc_t = ins.nxt
            else:
                pc_t = ins.zero
        if regs_t1[6] == 0 and regs_t1[7] == 0:
            if regs_t1[1] == cP_int(1, 0) and regs_t1[2] == 0 and regs_t1[5] == 1 and regs_t1[4] == 0:
                saw_cP10 = True
            if saw_cP10 and regs_t1[1] == cQ_int(2, 1) and regs_t1[2] == cPair(cP_int(1, 0), 0):
                saw_w1 = True
                break
    check(saw_cP10 and saw_w1, f"Guarded live tag=1 failed: cP10={saw_cP10} w1={saw_w1}")

    pl_t3 = cEncodeCmds4([(3, 0, 0)])
    regs_t3 = [2, 0, 0, 0, 0, 0, 0, 0, pl_t3]
    saw_q00 = saw_i00 = False
    pc_t3 = 21
    for _ in range(10000):
        ins = prog[pc_t3]
        if ins.kind == "INC":
            regs_t3[ins.reg] += 1
            pc_t3 = ins.nxt
        elif ins.kind == "JMP":
            pc_t3 = ins.nxt
        elif ins.kind == "DEC":
            if regs_t3[ins.reg] > 0:
                regs_t3[ins.reg] -= 1
                pc_t3 = ins.nxt
            else:
                pc_t3 = ins.zero
        if regs_t3[6] == 0 and regs_t3[7] == 0:
            if regs_t3[1] == cQ_int(0, 0) and regs_t3[2] == 0:
                saw_q00 = True
            if saw_q00 and regs_t3[1] == cI_int(0, 0) and regs_t3[2] == cPair(cQ_int(0, 0), 0):
                saw_i00 = True
                break
    check(saw_q00 and saw_i00, f"Guarded live tag=3 failed: q00={saw_q00} i00={saw_i00}")

    b_w, atoms_w, _ = init_base_builder(True)
    opQ_w = b_w.node(atoms_w["opI"], atoms_w["inc1"])
    wrap_loop_w = b_w.while_dec(4, b_w.seq([atoms_w["pd"], atoms_w["inc2"], opQ_w]))
    copy_a_d_w = b_w.seq([
        b_w.node(b_w.dec(3), b_w.node(b_w.inc(4), b_w.leaf(DAGPrim("incContinue", 6, 2)))),
        b_w.while_dec(6, b_w.inc(3)),
    ])
    w_dag = b_w.build(b_w.seq([b_w.seq([copy_a_d_w, wrap_loop_w]), b_w.halt()])).compact()
    w_prog = w_dag.to_rm_prog(inline_clr=True)
    for av in (0, 1, 2):
        st, _, _, rw = run_rm_until(w_prog, 0, [0, av, 0, av, 0, 1, 0, 0, 0], set(), max_steps=500000)
        exp_t = av
        for dv in range(av - 1, -1, -1):
            exp_t = cQ_int(dv + 2, exp_t)
        check(st == "HALT" and rw[1] == exp_t and rw[3] == av and rw[4] == 0 and rw[2] == 0,
              f"wrap_ge2({av}) failed: got {rw[1]}, exp {exp_t}")
    print("  PASS: SHIFT, MP, guarded tag=1 (s1==s2==0), guarded tag=3, wrap_ge2(0,1,2) verified.")

    # --- SUITE 4: 100% Exhaustive Site Window Audit ---
    print("\n[Suite 4] 100% Exhaustive Site Window Audit on Literal Table...")
    tm_loaded = CompiledTM(
        table=table, core=core, dag=dag, phys_reg=meta["phys_reg"],
        win_width=meta["win_width"], start_state=0,
        boot_mode=meta["boot_mode"], boot_steps=meta["boot_steps"],
    )
    aud = verify_decoder_windows(tm_loaded, fuel=max(600, 5 * meta["win_width"]))
    check(aud.ok, f"Site audit FAILED: {aud.errors[:5]}")
    print(f"  PASS: {aud.num_sites:,}/{aud.num_sites:,} sites PASS (max_fwd={aud.max_fwd_steps}, max_ret={aud.max_ret_steps}).")

    # --- SUITES 5 & 6: C99 Blank-Tape Lockstep + Positive-Halt Probes ---
    with tempfile.TemporaryDirectory() as sim_tmp:
        sim_bin = compile_cdag_sim(sim_tmp)

        print("\n[Suite 5] C99 Blank-Tape BB(3) Self-Boot + 10,000 Live RM Steps Exact Lockstep...")
        ok5, out5 = run_cdag_sim_lockstep(
            sim_bin=sim_bin, tbl_path=tbl_path, dag=dag, phys_reg=meta["phys_reg"],
            root_state=core.root, win_width=meta["win_width"],
            init_pc=meta["boot_init_pc"], init_logical_regs=meta["boot_init_logical_regs"],
            max_rm_steps=10000, clean_boot=(0, meta["boot_steps"]), inline_clr=True,
        )
        check(ok5 and "halted=0" in out5, f"C99 blank-tape lockstep FAILED:\n{out5}")
        print(f"  PASS (blank tape state 0, boot={meta['boot_steps']} steps): {out5}")

        print("\n[Suite 6] Literal Compiled Binary TM C99 Positive-Halt Smoke Tests...")
        ok6a, out6a = run_cdag_sim_lockstep(
            sim_bin=sim_bin, tbl_path=tbl_path, dag=dag, phys_reg=meta["phys_reg"],
            root_state=core.root, win_width=meta["win_width"],
            init_pc=21, init_logical_regs=[2, 2, 0, 0, 0, cI_int(2, 1), 0, 0, pl_mp_halt],
            max_rm_steps=50000, inline_clr=True,
        )
        check(ok6a and "halted=1" in out6a, f"C99 Halt 6a FAILED: {out6a}")
        print(f"  [PASS 6a] Unmodified {meta['tm_file']} [MP(1),SHIFT]: {out6a}")

        ok6b, out6b = run_cdag_sim_lockstep(
            sim_bin=sim_bin, tbl_path=tbl_path, dag=dag, phys_reg=meta["phys_reg"],
            root_state=core.root, win_width=meta["win_width"],
            init_pc=21, init_logical_regs=[2, 1, 0, 0, 0, 0, 0, 0, pl_sh],
            max_rm_steps=5000, inline_clr=True,
        )
        check(ok6b and "halted=1" in out6b, f"C99 Halt 6b FAILED: {out6b}")
        print(f"  [PASS 6b] Unmodified {meta['tm_file']} SHIFT(1,0): {out6b}")

    # --- SUITE 7: Exact-ZF171 Hilbert Refutation Compiler ---
    print("\n[Suite 7] Exact-ZF171 Hilbert Refutation Compiler (dynamic g_order/dc_mode/combine_p)...")
    run_all_killer_smoke_tests(
        g_order=meta["g_order"], dc_mode=meta["dc_mode"], combine_p=meta["combine_p"]
    )

    # --- SUITE 8: Exact Blank-Tape BB(3) Warm-Up Window Safety Audit ---
    print("\n[Suite 8] Blank-Tape BB(3) Warm-Up Window Safety Audit to Clean FETCH_CMD (pc=21)...")
    perm = list(meta["phys_reg"])
    sites = dag.sites()
    max_d = dag.max_depth()
    ones: Set[int] = set()
    q, h = 0, 0
    root_head = -3
    min_margin = 999999
    prev_W = 0
    hit_pc12 = None
    hit_clean_fetch = None
    for step in range(100000):
        if q == core.root and h == root_head:
            dec = decode_canonical_frame(ones, root_head, 9, dag)
            if dec is not None:
                pc_v, pregs_v, ww = dec
                lregs_v = [pregs_v[perm[lr]] for lr in range(9)]
                check(ww >= prev_W, f"Window shrank: {ww} < {prev_W} at step {step}")
                prev_W = ww
                margin = ww - len(sites[pc_v][0])
                if margin < min_margin:
                    min_margin = margin
                check(margin > 0, f"Window overflow at step {step}: W={ww}, plen={len(sites[pc_v][0])}")
                if pc_v == 12 and lregs_v == meta["boot_init_logical_regs"] and hit_pc12 is None:
                    hit_pc12 = (step, ww)
                if pc_v == 21 and lregs_v == [2, 0, 0, 0, 0, 0, 0, 0, 0] and hit_clean_fetch is None:
                    hit_clean_fetch = (step, ww)
                    check(ww > max_d, f"Clean FETCH_CMD W={ww} <= max_depth={max_d}")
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

    check(hit_pc12 is not None and hit_pc12[0] == meta["boot_steps"], f"pc=12 boot milestone mismatch: {hit_pc12}")
    check(hit_clean_fetch is not None and hit_clean_fetch[0] == meta["clean_fetch_step"] and hit_clean_fetch[1] == meta["clean_fetch_W"],
          f"Clean FETCH_CMD mismatch: {hit_clean_fetch}")
    check(min_margin == meta["warmup_min_W_margin"], f"min_W_margin {min_margin} != {meta['warmup_min_W_margin']}")
    print(
        f"  PASS: pc=12 at step {hit_pc12[0]:,} (W={hit_pc12[1]}) -> clean FETCH_CMD pc=21 (np=2, all 0) "
        f"at step {hit_clean_fetch[0]:,} (W={hit_clean_fetch[1]} >> max_d={max_d}, min_W_margin=+{min_margin}, 0 shrinks, 0 debris)."
    )

    print("\n" + "=" * 78)
    print(f"ALL 8 VERIFICATION SUITES PASSED 100% in {time.time() - t_start:.1f}s.")
    print("=" * 78)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        meta_f = sys.argv[1]
    else:
        cands = [f for f in os.listdir(HERE) if f.endswith("_meta.json")]
        check(len(cands) == 1, f"Expected 1 *_meta.json in {HERE}, found {cands}")
        meta_f = os.path.join(HERE, cands[0])
    verify_all(meta_f)
