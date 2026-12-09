# maxilism | CC BY 4.0
"""Exhaustive Window-Level Decoder Verifier & Python Lockstep Simulator.

Mirrors the Lean 4 verification strategy of ZF171 / zf_173:
  1. Checks the (18 + 2R)-state VM core hardware invariants (`check_core_hw`).
  2. Exhaustively executes EVERY leaf site of `DAGTree` inside the finite
     address window `[-W .. +8]` (checking forward descent, selector entry,
     return walks from `readSuccess` and `readZero`, exact successor address,
     and untouched `homeGuard`), proving 100% functional equivalence with the
     abstract `RMProg`!
  3. Optionally executes full-tape TM simulation in lockstep with the abstract
     `RMProg` to verify zero tape debris and exact register file equality.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .compiler import CompiledTM
from .core import HOME_GUARD, Transition, VMCoreSpec, build_canonical_frame
from .ir import DAGPrim, DAGTree, RMInstr


@dataclass
class WindowAuditResult:
    ok: bool
    num_sites: int
    used_states: Set[int]
    used_arms: Set[Tuple[int, int]]
    max_fwd_steps: int
    max_ret_steps: int
    errors: List[str]


def check_core_hw(table: List[List[Transition]], core: VMCoreSpec) -> List[str]:
    """Verify every required VM core transition matches the exact hardware spec."""
    errs: List[str] = []

    def req(s: int, b: int, expected: Transition, name: str) -> None:
        if table[s][b] != expected:
            errs.append(f"core {name} ({s},{b}): got {table[s][b]}, expected {expected}")

    req(core.copy0, 0, (1, -1, core.copy1), "copy0/0")
    req(core.copy0, 1, (1, -1, core.copy0), "copy0/1")
    req(core.copy1, 0, (1, +1, core.del_test), "copy1/0")
    req(core.copy1, 1, (0, -1, core.copy0), "copy1/1")
    req(core.del_begin, 0, (0, +1, core.read_zero), "del_begin/0")
    req(core.del_begin, 1, (1, -1, core.del_test), "del_begin/1")
    req(core.del_test, 0, (0, +1, core.ret_z), "del_test/0")
    req(core.del_test, 1, (0, +1, core.ret_s), "del_test/1")
    req(core.gate_arith, 0, (1, +1, core.read_success), "gate_arith/0")
    req(core.gate_arith, 1, (1, -1, core.copy1), "gate_arith/1")
    req(core.ret_s, 0, (0, +1, core.gate_arith), "ret_s/0")
    req(core.ret_s, 1, (1, -1, core.ret_s), "ret_s/1")
    req(core.ret_z, 0, (0, +1, core.del_begin), "ret_z/0")
    req(core.ret_z, 1, (1, +1, core.ret_z), "ret_z/1")

    for j in range(1, core.num_regs + 2):
        req(core.chain_i[j], 0, (0, -1, core.chain_i[j - 1]), f"chainI[{j}]/0")
        req(core.chain_i[j], 1, (1, -1, core.chain_i[j]), f"chainI[{j}]/1")
        req(core.chain_d[j], 0, (0, -1, core.chain_d[j - 1]), f"chainD[{j}]/0")
        req(core.chain_d[j], 1, (1, -1, core.chain_d[j]), f"chainD[{j}]/1")

    req(core.read_success, 0, (0, +1, core.scan_even), "read_success/0")
    req(core.read_success, 1, (1, +1, core.read_success), "read_success/1")
    req(core.read_zero, 0, (1, +1, core.inc_carry), "read_zero/0")
    req(core.read_zero, 1, (1, +1, core.read_zero), "read_zero/1")
    req(core.inc_carry, 0, (0, -1, core.read_zero), "inc_carry/0")
    req(core.inc_carry, 1, (0, +1, core.scan_even), "inc_carry/1")
    req(core.scan_even, 0, (0, -1, core.chk0), "scan_even/0")
    req(core.scan_even, 1, (1, +1, core.scan_odd), "scan_even/1")
    req(core.scan_odd, 0, (0, +1, core.scan_even), "scan_odd/0")
    req(core.scan_odd, 1, (1, +1, core.scan_even), "scan_odd/1")
    req(core.chk0, 0, (0, +1, core.read_success), "chk0/0")
    req(core.chk0, 1, (1, -1, core.chk1), "chk0/1")
    req(core.chk1, 0, (0, +1, core.read_success), "chk1/0")
    req(core.chk1, 1, (1, -1, core.chk2), "chk1/1")
    req(core.chk2, 0, (0, +1, core.read_success), "chk2/0")
    req(core.chk2, 1, (1, -1, core.chk3), "chk2/1")
    req(core.chk3, 0, (0, -1, core.root), "chk3/0")
    req(core.chk3, 1, (1, -1, core.chk1), "chk3/1")

    return errs


def make_window(path: str, cells: int) -> Tuple[int, ...]:
    """Finite program window matching ZF171/scripts/audit_decoder.py:
      indices `0 .. cells-1`: reversed complemented path padded on the left with 1s
                              (so index `cells-1` is root bit `1 - path[0]`, index `0` is left gate edge `1`)
      indices `cells .. cells+7`: HOME_GUARD = (0, 1, 1, 1, 1, 1, 1, 0)
    """
    bits = tuple(1 - int(c) for c in path)
    if len(bits) >= cells:
        raise ValueError(f"path len {len(bits)} >= window cells {cells}")
    return (bits + (1,) * (cells - len(bits)))[::-1] + HOME_GUARD


def verify_decoder_windows(
    tm: CompiledTM,
    fuel: int = 400,
    allow_bypass: bool = True,
) -> WindowAuditResult:
    """Exhaustively audit EVERY site of `tm.dag` inside the finite window."""
    errs = check_core_hw(tm.table, tm.core)
    if errs:
        return WindowAuditResult(False, tm.dag.size, set(), set(), 0, 0, errs)

    dag = tm.dag
    sites = dag.sites()
    prog = dag.to_rm_prog(tm.phys_reg, inline_clr=False)
    prog_inline = dag.to_rm_prog(tm.phys_reg, inline_clr=True) if allow_bypass else prog

    cells = tm.win_width + 1  # index 0 is gate boundary cell (always 1), index cells-1 is root!
    root_idx = cells - 1
    windows = [make_window(path, cells) for path, _ in sites]
    pc_of: Dict[Tuple[int, ...], int] = {w: pc for pc, w in enumerate(windows)}
    if len(pc_of) != len(sites):
        return WindowAuditResult(False, len(sites), set(), set(), 0, 0, ["Duplicate site windows!"])

    sel_inc_map = {tm.core.selector_inc(r): r for r in range(tm.core.num_regs)}
    sel_dec_map = {tm.core.selector_dec(r): r for r in range(tm.core.num_regs)}

    used_states: Set[int] = set(tm.core.core_state_ids())
    used_arms: Set[Tuple[int, int]] = set()
    max_fwd = 0
    max_ret = 0

    table = tm.table
    root = tm.core.root

    def run_window(init_cells: Tuple[int, ...], q0: int, h0: int, stop_on_gate: bool) -> Tuple[Optional[int], int, Tuple[int, ...], int]:
        data = list(init_cells)
        q, h = q0, h0
        n_cells = len(data)
        for step in range(fuel):
            if step > 0:
                if stop_on_gate and h == 0:
                    return q, h, tuple(data), step
                if q == root and h == root_idx:
                    return q, h, tuple(data), step
            if not (0 <= h < n_cells):
                return -2, h, tuple(data), step  # out of bounds
            b = data[h]
            used_states.add(q)
            used_arms.add((q, b))
            tr = table[q][b]
            if tr is None:
                return None, h, tuple(data), step + 1
            w, d, q = tr
            data[h] = w
            h += d
        return -1, h, tuple(data), fuel  # fuel exhausted

    for pc, (path, op) in enumerate(sites):
        expected = prog[pc]
        expected_alt = prog_inline[pc]

        is_jmp_or_halt = expected.kind in ("JMP", "HALT") and expected_alt.kind in ("JMP", "HALT")
        q_end, h_end, out_win, fsteps = run_window(windows[pc], root, root_idx, stop_on_gate=not is_jmp_or_halt)
        if fsteps > max_fwd:
            max_fwd = fsteps

        if q_end == -1:
            errs.append(f"site {pc} ({op.short()}): forward fuel exhausted")
            continue
        if q_end == -2:
            errs.append(f"site {pc} ({op.short()}): left window bounds at h={h_end}")
            continue

        # Decode observed instruction!
        if q_end is None:
            obs = RMInstr("HALT")
        elif q_end == root and h_end == root_idx:
            if out_win not in pc_of:
                errs.append(f"site {pc} ({op.short()}): JMP landed on invalid window")
                continue
            obs = RMInstr("JMP", -1, pc_of[out_win])
        elif h_end == 0:
            if out_win[0] != 1:
                errs.append(f"site {pc} ({op.short()}): gate cell corrupted (0 instead of 1)")
                continue
            if q_end in sel_inc_map:
                r = sel_inc_map[q_end]
                rq, rh, rwin, rsteps = run_window(out_win, tm.core.read_success, 1, stop_on_gate=False)
                if rsteps > max_ret:
                    max_ret = rsteps
                if rq != root or rh != root_idx or rwin not in pc_of:
                    errs.append(f"site {pc} ({op.short()}): INC return failed (q={rq}, h={rh})")
                    continue
                obs = RMInstr("INC", r, pc_of[rwin])
            elif q_end in sel_dec_map:
                r = sel_dec_map[q_end]
                rq1, rh1, rwin1, rs1 = run_window(out_win, tm.core.read_success, 1, stop_on_gate=False)
                rq2, rh2, rwin2, rs2 = run_window(out_win, tm.core.read_zero, 1, stop_on_gate=False)
                max_ret = max(max_ret, rs1, rs2)
                if rq1 != root or rh1 != root_idx or rwin1 not in pc_of:
                    errs.append(f"site {pc} ({op.short()}): DEC nz-return failed (q={rq1}, h={rh1})")
                    continue
                if rq2 != root or rh2 != root_idx or rwin2 not in pc_of:
                    errs.append(f"site {pc} ({op.short()}): DEC z-return failed (q={rq2}, h={rh2})")
                    continue
                obs = RMInstr("DEC", r, pc_of[rwin1], pc_of[rwin2])
            else:
                errs.append(f"site {pc} ({op.short()}): reached gate in non-selector state {q_end}")
                continue
        else:
            errs.append(f"site {pc} ({op.short()}): unexpected stop q={q_end}, h={h_end}")
            continue

        if obs != expected and obs != expected_alt:
            errs.append(f"site {pc} ({op.short()}): mismatch obs={obs}, expected={expected}")
            if len(errs) >= 20:
                break

    return WindowAuditResult(
        ok=(len(errs) == 0),
        num_sites=len(sites),
        used_states=used_states,
        used_arms=used_arms,
        max_fwd_steps=max_fwd,
        max_ret_steps=max_ret,
        errors=errs,
    )


def parse_frame_from_tape(
    ones: Set[int],
    head: int,
    num_regs: int,
    dag: DAGTree,
) -> Tuple[int, List[int], int]:
    """Decode `(pc, phys_regs, gate_dist)` from a full tape at `(root, head)`.

    Parses strictly from the leftmost 1 (`min(ones)`) rightward across the R
    unary register blocks `1^{v_{R-1}+1} 0 ... 1^{v_0+1}` to locate the exact
    double-zero gate `[0, 0]` unambiguously (even when the address window
    contains consecutive logical 1s = tape 00!).
    """
    # Check homeGuard at head+1 .. head+8
    for i, b in enumerate(HOME_GUARD):
        if int((head + 1 + i) in ones) != b:
            raise ValueError(f"homeGuard mismatch at offset +{i + 1}")
    if not ones:
        raise ValueError("Empty tape")

    # Verify no right tape debris beyond homeGuard
    for x in ones:
        if x > head + len(HOME_GUARD):
            raise ValueError(f"Right tape debris at cell {x} (> {head + len(HOME_GUARD)})")

    # Scan rightward from min(ones) across R register blocks (r = R-1 down to 0)
    pos = min(ones)
    rev_regs: List[int] = []
    for k in range(num_regs):
        cnt = 0
        while pos in ones:
            cnt += 1
            pos += 1
        if cnt < 1:
            raise ValueError(f"Missing register block {num_regs - 1 - k} at cell {pos}")
        rev_regs.append(cnt - 1)
        if k < num_regs - 1:
            # Expect single separator 0 followed by next register's 1
            if pos in ones or ((pos + 1) not in ones):
                raise ValueError(f"Invalid separator after register block {num_regs - 1 - k} at cell {pos}")
            pos += 1

    # Immediately to the right of register 0 must be the double-zero gate [0, 0] at pos, pos+1
    if (pos in ones) or ((pos + 1) in ones):
        raise ValueError(f"Expected double-zero gate at cells {pos},{pos+1}")
    gate_right = pos + 1
    gate_dist = head - gate_right
    if gate_dist < 1:
        raise ValueError(f"Invalid gate_dist={gate_dist} (gate_right={gate_right}, head={head})")

    regs = list(reversed(rev_regs))

    # Decode logical path from head leftward to gate_right + 1
    path_bits = "".join("0" if (head - j) in ones else "1" for j in range(gate_dist))
    pc = dag.locate(path_bits)
    if pc is None:
        raise ValueError(f"Invalid path on tape: {path_bits!r}")

    return pc, regs, gate_dist


def verify_lockstep_python(
    tm: CompiledTM,
    init_pc: int = 0,
    init_logical_regs: Optional[Sequence[int]] = None,
    max_rm_steps: int = 2000,
    max_tm_steps_per_instr: int = 50000,
) -> Tuple[bool, int, int, List[int], bool]:
    """Run the compiled TM in exact instruction-for-instruction lockstep against
    the abstract `RMProg`.

    Returns `(ok, rm_steps, tm_steps, final_logical_regs, halted)`.
    """
    dag = tm.dag
    num_regs = dag.num_regs
    prog = dag.to_rm_prog(tm.phys_reg, inline_clr=False)
    sites = dag.sites()

    lregs = [0] * num_regs if init_logical_regs is None else list(init_logical_regs)
    pregs = [0] * num_regs
    for lr, v in enumerate(lregs):
        pregs[tm.phys_reg[lr]] = v

    if tm.boot_mode == "clean":
        ones: Set[int] = set()
        q, h = tm.start_state, 0
        for _ in range(tm.boot_steps):
            tr = tm.table[q][int(h in ones)]
            if not (tr is not None):
                raise RuntimeError("Unexpected halt during clean boot")
            w, d, q = tr
            if w:
                ones.add(h)
            else:
                ones.discard(h)
            h += d
        if not (q == tm.core.root):
            raise RuntimeError(f"Clean boot ended in state {q} != root {tm.core.root}")
        frame_head = h
    else:
        ones = build_canonical_frame(sites[init_pc][0], pregs, tm.win_width, head=0)
        q, h = tm.core.root, 0
        frame_head = 0

    pc = init_pc
    # Verify initial frame matches!
    t_pc, t_regs, _ = parse_frame_from_tape(ones, frame_head, num_regs, dag)
    if not (t_pc == pc and t_regs == pregs):
        raise RuntimeError(f"Initial frame mismatch: ({t_pc},{t_regs}) vs ({pc},{pregs})")

    rm_steps = 0
    tm_steps = 0
    halted = False

    while rm_steps < max_rm_steps:
        ins = prog[pc]
        # Advance TM until it returns to (root, frame_head) or halts!
        tm_halted = False
        sub = 0
        while sub < max_tm_steps_per_instr:
            tr = tm.table[q][int(h in ones)]
            tm_steps += 1
            sub += 1
            if tr is None:
                tm_halted = True
                break
            w, d, q = tr
            if w:
                ones.add(h)
            else:
                ones.discard(h)
            h += d
            if q == tm.core.root and h == frame_head:
                break
        else:
            raise RuntimeError(f"TM exceeded {max_tm_steps_per_instr} steps on RM step {rm_steps}, pc={pc}")

        # Advance abstract RM by 1 step!
        rm_steps += 1
        if ins.kind == "HALT":
            if not (tm_halted):
                raise RuntimeError(f"Expected TM halt at pc={pc}, but TM continued!")
            halted = True
            break
        if not (not tm_halted):
            raise RuntimeError(f"Unexpected TM halt at pc={pc} ({ins})")
        if ins.kind == "JMP":
            pc = ins.nxt
        elif ins.kind == "INC":
            pregs[ins.reg] += 1
            pc = ins.nxt
        elif ins.kind == "DEC":
            if pregs[ins.reg] > 0:
                pregs[ins.reg] -= 1
                pc = ins.nxt
            else:
                pc = ins.zero

        # Check exact frame equivalence (zero tape debris + exact registers + exact PC!)
        t_pc, t_regs, _ = parse_frame_from_tape(ones, frame_head, num_regs, dag)
        if t_pc != pc or t_regs != pregs:
            raise AssertionError(
                f"Lockstep mismatch at rm_step={rm_steps}: TM=({t_pc}, {t_regs}) vs RM=({pc}, {pregs})"
            )

    # Unmap physical registers back to logical order
    inv_perm = [0] * num_regs
    for lr, pr in enumerate(tm.phys_reg):
        inv_perm[pr] = lr
    final_lregs = [0] * num_regs
    for pr, v in enumerate(pregs):
        final_lregs[inv_perm[pr]] = v

    return True, rm_steps, tm_steps, final_lregs, halted


def export_rm_prog_for_c99(tm: CompiledTM, path: str, inline_clr: bool = False) -> None:
    """Export the resolved physical RMProg to the simple text format consumed by `sim/cdag_sim lockstep`."""
    sites = tm.dag.sites()
    prog = tm.dag.to_rm_prog(tm.phys_reg, inline_clr=inline_clr)
    with open(path, "w", encoding="utf-8") as f:
        for (pstr, _), ins in zip(sites, prog):
            f.write(f"{pstr} {ins.kind} {ins.reg} {ins.nxt} {ins.zero}\n")


def verify_lockstep_c99(
    tm: CompiledTM,
    work_dir: str,
    init_pc: int = 0,
    init_logical_regs: Optional[Sequence[int]] = None,
    max_rm_steps: int = 10000,
    inline_clr: bool = False,
) -> Tuple[bool, int, int, List[int], bool, str]:
    """Run the fast C99 `sim/cdag_sim lockstep` binary to verify exact instruction-for-instruction
    equivalence between `tm` and `tm.dag`'s abstract RMProg."""
    import os
    import re
    import subprocess

    os.makedirs(work_dir, exist_ok=True)
    sim_bin = compile_cdag_sim(work_dir)
    tm_path = os.path.join(work_dir, "_lockstep.tm")
    rm_path = os.path.join(work_dir, "_lockstep.rm")
    tm.save_tm(tm_path)
    export_rm_prog_for_c99(tm, rm_path, inline_clr=inline_clr)

    num_regs = tm.dag.num_regs
    lregs = [0] * num_regs if init_logical_regs is None else list(init_logical_regs)
    pregs = [0] * num_regs
    for lr, v in enumerate(lregs):
        pregs[tm.phys_reg[lr]] = v
    regs_csv = ",".join(str(x) for x in pregs)

    cmd = [
        sim_bin, "lockstep",
        tm_path, rm_path,
        str(tm.core.root), str(num_regs), str(tm.win_width),
        str(init_pc), regs_csv, str(max_rm_steps),
    ]
    if tm.boot_mode == "clean":
        cmd += ["clean", str(tm.start_state), str(tm.boot_steps)]

    proc = subprocess.run(cmd, capture_output=True, text=True)
    out = (proc.stdout + proc.stderr).strip()
    if proc.returncode != 0:
        return False, 0, 0, [], False, out

    m = re.search(
        r"rm_steps=(\d+)\s+tm_steps=(\d+)\s+halted=(\d+)\s+final_pc=(\d+)\s+gate_dist=(\d+)\s+regs=([0-9,]+)",
        out,
    )
    if not m:
        return False, 0, 0, [], False, out
    rm_steps = int(m.group(1))
    tm_steps = int(m.group(2))
    halted = bool(int(m.group(3)))
    final_pregs = [int(x) for x in m.group(6).split(",")]
    # Unmap physical -> logical
    inv_perm = [0] * num_regs
    for lr, pr in enumerate(tm.phys_reg):
        inv_perm[pr] = lr
    final_lregs = [0] * num_regs
    for pr, v in enumerate(final_pregs):
        final_lregs[inv_perm[pr]] = v
    return True, rm_steps, tm_steps, final_lregs, halted, out


def compile_cdag_sim(work_dir: str) -> str:
    """Compile bundled cdag_sim.c into work_dir (auto-deleted temporary dir) and return binary path."""
    import os
    import shutil
    import subprocess

    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cdag_sim.c")
    bin_path = os.path.join(work_dir, "cdag_sim")
    if os.path.exists(bin_path):
        return bin_path
    cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No C99 compiler found (set CC or install cc/gcc/clang)")
    subprocess.run([cc, "-O3", "-std=c99", "-o", bin_path, src], check=True)
    return bin_path


def extract_tm_graph(
    table: List[List[Transition]],
    core: VMCoreSpec,
    dag: DAGTree,
    win_width: int,
    overrides: Optional[Dict[int, str]] = None,
    fuel: int = 400,
) -> List[RMInstr]:
    """Extract the exact RMInstr graph executed by `table` across all DAG sites."""
    sites = dag.sites()
    cells = win_width + 1
    root_idx = cells - 1
    root = core.root
    ov = overrides or {}
    windows = [make_window(ov.get(pc, p), cells) for pc, (p, _) in enumerate(sites)]
    pc_of = {w: pc for pc, w in enumerate(windows)}
    sel_inc = {core.selector_inc(r): r for r in range(core.num_regs)}
    sel_dec = {core.selector_dec(r): r for r in range(core.num_regs)}
    graph: List[RMInstr] = []
    for pc, (path, op) in enumerate(sites):
        is_clear = (
            pc > 0 and op.kind == "continueTo" and op.depth == 1
            and sites[pc - 1][1].kind == "dec"
            and sites[pc - 1][0] == path[:-1] + "0" and path.endswith("1")
        )
        is_jh = op.kind in ("jmpSib", "jmpLR", "jmpRZ", "breakTo", "continueTo", "halt") and not is_clear
        data = list(windows[pc])
        q, h = root, root_idx
        halted = False
        for step in range(fuel):
            if step > 0 and (((not is_jh) and h == 0) or (q == root and h == root_idx)):
                break
            tr = table[q][data[h]]
            if tr is None:
                halted = True
                break
            data[h] = tr[0]; h += tr[1]; q = tr[2]
        if halted:
            graph.append(RMInstr("HALT"))
        elif q == root and h == root_idx:
            graph.append(RMInstr("JMP", -1, pc_of[tuple(data)]))
        elif h == 0 and data[0] == 1:
            def ret(rq0: int) -> int:
                d2 = list(data); rq, rh = rq0, 1
                for step in range(fuel):
                    if step > 0 and rq == root and rh == root_idx:
                        return pc_of[tuple(d2)]
                    tr = table[rq][d2[rh]]
                    if tr is None:
                        raise RuntimeError(f"Unexpected HALT during return at site {pc}")
                    d2[rh] = tr[0]; rh += tr[1]; rq = tr[2]
                raise RuntimeError(f"Return fuel exhausted at site {pc}")
            if q in sel_inc:
                graph.append(RMInstr("INC", sel_inc[q], ret(core.read_success)))
            elif q in sel_dec:
                graph.append(RMInstr("DEC", sel_dec[q], ret(core.read_success), ret(core.read_zero)))
            else:
                raise RuntimeError(f"Site {pc} landed in non-selector {q}")
        else:
            raise RuntimeError(f"Unexpected end at site {pc}: q={q}, h={h}")
    return graph
