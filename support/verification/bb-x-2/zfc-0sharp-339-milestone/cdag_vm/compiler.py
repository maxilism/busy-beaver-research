# maxilism | CC BY 4.0
"""Contextual-DAG Binary Turing Machine Compiler.

Compiles any valid `DAGTree` into a binary Turing machine running on the
parametric `(18 + 2R)`-state Leftward-Shifting Unary Register VM core.

Features:
  - 1 state per internal DAG node (zero call/return stack overhead),
  - Zero-extra-state direct compilation of `dec(edge=0)`, `inc(edge=0)`,
    `clrDec(edge=1)`, `decCont1(edge=1)`, `incContinue(d=1,edge=1)`,
    `continueTo(d=1,edge=1)`, `breakTo(d=1,edge=0)`, `jmpSib(edge=0)`, `halt`,
  - Minimal on-demand shared leaf-action helper states (`incCarry[r]`,
    `decCarry[r]`, `cut0_jmp[k]`, `cut1_jmp[k]`, `cut1_inc[r,k]`,
    `cut0_inc[r,k]`),
  - Clean serialization to `.tm` table format (identical to zf_173 / ZF171).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .core import HOME_GUARD, Transition, VMCoreSpec, build_vm_core, build_clean_booter
from .ir import DAGPrim, DAGTree


@dataclass
class CompiledTM:
    """Compiled binary Turing machine plus metadata."""
    table: List[List[Transition]]
    core: VMCoreSpec
    dag: DAGTree
    phys_reg: List[int]
    win_width: int
    start_state: int  # equal to core.root if boot='none', else boot entry state
    boot_mode: str = "none"
    boot_steps: int = 0
    boot_init_path: str = ""
    boot_init_regs: Tuple[int, ...] = ()
    node_to_state: Dict[int, int] = field(default_factory=dict)
    helper_states: Dict[Tuple, int] = field(default_factory=dict)

    @property
    def num_states(self) -> int:
        return len(self.table)

    def num_defined_transitions(self) -> int:
        return sum(1 for row in self.table for tr in row if tr is not None)

    def to_tm_text(self) -> str:
        """Serialize to standard `wDs wDs` text format (1 line per state)."""
        lines: List[str] = []
        for row in self.table:
            toks = []
            for tr in row:
                if tr is None:
                    toks.append("---")
                else:
                    w, d, nxt = tr
                    toks.append(f"{w}{'R' if d == 1 else 'L'}{nxt}")
            lines.append(" ".join(toks))
        return "\n".join(lines) + "\n"

    def save_tm(self, path: str) -> None:
        with open(path, "w", encoding="utf-8") as f:
            f.write(self.to_tm_text())


def compile_dag(
    dag: DAGTree,
    phys_reg: Optional[Sequence[int]] = None,
    win_width: Optional[int] = None,
    boot: str = "none",
    init_pc: int = 0,
    init_regs: Optional[Sequence[int]] = None,
    check_guard: bool = True,
) -> CompiledTM:
    """Compile a `DAGTree` directly into a binary TM table.

    Parameters
    ----------
    dag : DAGTree
        Structured binary-tree program DAG.
    phys_reg : optional permutation [0..R-1] -> [0..R-1]
        Mapping from logical register index to physical tape register slot.
    win_width : optional int
        Minimum window width W (defaults to max(dag.max_depth() + 1, 8)).
    boot : 'none' | 'clean'
        'none' produces the pure core+decoder TM entering at `core.root` on
        a canonical tape frame; 'clean' appends a deterministic blank-tape
        booter initializing `(init_pc, init_regs, win_width)`.
    """
    dag = dag.compact()
    num_regs = dag.num_regs
    if phys_reg is None:
        perm = list(range(num_regs))
    else:
        perm = list(phys_reg)
        if sorted(perm) != list(range(num_regs)):
            raise ValueError(f"phys_reg must be a permutation of 0..{num_regs - 1}")

    if check_guard:
        ok, violations = dag.check_home_guard_invariant()
        if not ok:
            pc, p, reason = violations[0]
            raise ValueError(
                f"homeGuard invariant violated ({len(violations)} issues, first at pc={pc}, "
                f"path={p!r}, reason={reason}). Rebalance left-leaning chains (max 0-run <= 5)."
            )

    max_d = dag.max_depth()
    W = max(max_d + 1, 8) if win_width is None else win_width
    if W < max_d:
        raise ValueError(f"win_width {W} < max DAG depth {max_d}")

    # Allocate core states [0 .. 18+2R-1], then internal DAG nodes starting at `root`.
    n_core = 18 + 2 * num_regs
    root_state = n_core
    table, core = build_vm_core(num_regs, root_state=root_state)

    # Map every reachable internal DAG node to a dedicated TM state (root first!).
    internal_ids = dag.internal_node_ids()
    # Ensure root_id is mapped to `root_state`!
    if dag.nodes[dag.root_id].is_leaf:
        raise ValueError("DAG root must be an internal node (at least 2 leaves)")
    ordered_internal = [dag.root_id] + [nid for nid in internal_ids if nid != dag.root_id]
    node_to_state: Dict[int, int] = {}
    for nid in ordered_internal:
        sid = len(table)
        node_to_state[nid] = sid
        table.append([None, None])
    if not (node_to_state[dag.root_id] == root_state):
        raise RuntimeError('node_to_state[dag.root_id] == root_state')

    # On-demand shared helper state allocator
    helper_states: Dict[Tuple, int] = {}

    def alloc_helper(key: Tuple) -> int:
        if key in helper_states:
            return helper_states[key]
        sid = len(table)
        helper_states[key] = sid
        table.append([None, None])
        kind = key[0]

        if kind == "incCarry":
            # key = ("incCarry", phys_r)
            # Scan right erasing logical 1s (0 -> 1R), flip first logical 0 (1 -> 0L chainI)
            pr = key[1]
            table[sid] = [(1, +1, sid), (0, -1, core.selector_inc(pr))]
        elif kind == "decCarry":
            # key = ("decCarry", phys_r)
            # Identical to incCarry but enters chainD!
            pr = key[1]
            table[sid] = [(1, +1, sid), (0, -1, core.selector_dec(pr))]
        elif kind == "cut1_jmp":
            # key = ("cut1_jmp", k) for k >= 1
            # Scan right skipping 1s (logical 0s), erasing k zeros (logical 1s), then readSuccess
            k = key[1]
            nxt0 = core.read_success if k == 1 else alloc_helper(("cut1_jmp", k - 1))
            table[sid] = [(1, +1, nxt0), (1, +1, sid)]
        elif kind == "cut0_jmp":
            # key = ("cut0_jmp", k) for k >= 1
            # Scan right erasing 0s (logical 1s) and skipping k ones (logical 0s), then incCarry
            k = key[1]
            nxt1 = core.inc_carry if k == 1 else alloc_helper(("cut0_jmp", k - 1))
            table[sid] = [(1, +1, sid), (1, +1, nxt1)]
        elif kind == "cut1_inc":
            # key = ("cut1_inc", phys_r, k) for k >= 1
            # Scan right skipping 1s, erasing k zeros; on k-th zero turn LEFT into chainI!
            pr, k = key[1], key[2]
            if k == 1:
                table[sid] = [(1, -1, core.selector_inc(pr)), (1, +1, sid)]
            else:
                nxt0 = alloc_helper(("cut1_inc", pr, k - 1))
                table[sid] = [(1, +1, nxt0), (1, +1, sid)]
        elif kind == "cut0_inc":
            # key = ("cut0_inc", phys_r, k) for k >= 1
            # Scan right erasing 0s and skipping k ones, then enter incCarry[pr]!
            pr, k = key[1], key[2]
            nxt1 = alloc_helper(("incCarry", pr)) if k == 1 else alloc_helper(("cut0_inc", pr, k - 1))
            table[sid] = [(1, +1, sid), (1, +1, nxt1)]
        elif kind == "jmp_rz":
            # key = ("jmp_rz",)
            # Starting after erasing leaf's 0->1: skip 1s (logical 0s), on first 0 enter read_zero!
            # Actually read_zero ALREADY skips 1s (1 -> 1R read_zero) and on 0 does 1R inc_carry!!
            # So jmp_rz doesn't even need a helper — it IS `core.read_zero`!
            raise AssertionError("jmp_rz uses core.read_zero directly")
        else:
            raise ValueError(f"Unknown helper key: {key}")

        return sid

    def compile_leaf_transition(op: DAGPrim, edge: int) -> Transition:
        """Compile leaf `op` reached from its parent via logical `edge` in {0, 1}.
        Tape bit read at this step is `b = 1 - edge`.
        """
        k = op.kind
        if k == "halt":
            return None

        if k == "inc":
            pr = perm[op.reg]
            if edge == 0:
                # tape reads 1 (logical 0) -> write 0 (logical 1), go L to chainI
                return (0, -1, core.selector_inc(pr))
            else:
                # tape reads 0 (logical 1) -> write 1 (logical 0), carry right in incCarry[pr]
                return (1, +1, alloc_helper(("incCarry", pr)))

        if k == "dec":
            pr = perm[op.reg]
            if edge == 0:
                # tape reads 1 (logical 0) -> write 0 (logical 1), go L to chainD
                return (0, -1, core.selector_dec(pr))
            else:
                # tape reads 0 (logical 1) -> write 1, carry right in decCarry[pr]
                return (1, +1, alloc_helper(("decCarry", pr)))

        if k == "clrDec":
            pr = perm[op.reg]
            if edge != 1:
                raise ValueError("clrDec must sit on a 1-edge (right child); use while_dec on 0-edge")
            # Keep tape 0 (logical 1), go L to chainD: nz loops here, z increments via readZero!
            return (0, -1, core.selector_dec(pr))

        if k == "decCont1":
            pr = perm[op.reg]
            if edge != 1:
                raise ValueError("decCont1 must sit on a 1-edge (right child)")
            # Erase tape 0 -> 1 (logical 1 -> 0), go L to chainD!
            return (1, -1, core.selector_dec(pr))

        if k == "incContinue":
            pr = perm[op.reg]
            d = op.depth
            if edge == 1:
                if d == 1:
                    return (1, -1, core.selector_inc(pr))
                return (1, +1, alloc_helper(("cut1_inc", pr, d - 1)))
            else:
                return (1, +1, alloc_helper(("cut1_inc", pr, d)))

        if k == "incBreak":
            pr = perm[op.reg]
            d = op.depth
            if edge == 0:
                if d == 1:
                    return (1, +1, alloc_helper(("incCarry", pr)))
                return (1, +1, alloc_helper(("cut0_inc", pr, d - 1)))
            else:
                return (1, +1, alloc_helper(("cut0_inc", pr, d)))

        if k == "continueTo":
            d = op.depth
            if edge == 1:
                if d == 1:
                    return (1, +1, core.read_success)
                return (1, +1, alloc_helper(("cut1_jmp", d - 1)))
            else:
                return (1, +1, alloc_helper(("cut1_jmp", d)))

        if k == "breakTo":
            d = op.depth
            if edge == 0:
                if d == 1:
                    return (1, +1, core.inc_carry)
                return (1, +1, alloc_helper(("cut0_jmp", d - 1)))
            else:
                return (1, +1, alloc_helper(("cut0_jmp", d)))

        if k == "jmpSib":
            if edge != 0:
                raise ValueError("jmpSib must sit on a 0-edge")
            return (0, +1, core.read_success)

        if k == "jmpRZ":
            if edge != 1:
                raise ValueError("jmpRZ must sit on a 1-edge")
            # Drop trailing 1 (0 -> 1R), then readZero skips 1s, erases next 0 and carries!
            return (1, +1, core.read_zero)

        raise ValueError(f"Unsupported leaf op in compiler: {op}")

    # Populate transitions for all internal DAG nodes
    for nid in ordered_internal:
        nd = dag.nodes[nid]
        sid = node_to_state[nid]
        # Left child = logical edge 0 = tape bit 1
        lnd = dag.nodes[nd.left]
        if lnd.is_leaf:
            tr1 = compile_leaf_transition(lnd.leaf, edge=0)
        else:
            tr1 = (1, -1, node_to_state[nd.left])
        # Right child = logical edge 1 = tape bit 0
        rnd = dag.nodes[nd.right]
        if rnd.is_leaf:
            tr0 = compile_leaf_transition(rnd.leaf, edge=1)
        else:
            tr0 = (0, -1, node_to_state[nd.right])
        table[sid] = [tr0, tr1]

    start_state = root_state
    boot_steps = 0
    boot_path = ""
    boot_regs_t: Tuple[int, ...] = ()

    if boot == "clean":
        sites = dag.sites()
        boot_path = sites[init_pc][0]
        iregs = [0] * num_regs if init_regs is None else list(init_regs)
        if len(iregs) != num_regs:
            raise ValueError(f"init_regs len {len(iregs)} != num_regs {num_regs}")
        # Map logical init_regs to physical register slots!
        phys_init = [0] * num_regs
        for lr, val in enumerate(iregs):
            phys_init[perm[lr]] = val
        boot_regs_t = tuple(phys_init)
        table, start_state, boot_steps = build_clean_booter(
            table, core, boot_path, phys_init, W
        )
    elif boot != "none":
        raise ValueError(f"Unknown boot mode: {boot!r} (expected 'none' or 'clean')")

    return CompiledTM(
        table=table,
        core=core,
        dag=dag,
        phys_reg=perm,
        win_width=W,
        start_state=start_state,
        boot_mode=boot,
        boot_steps=boot_steps,
        boot_init_path=boot_path,
        boot_init_regs=boot_regs_t,
        node_to_state=node_to_state,
        helper_states=helper_states,
    )
