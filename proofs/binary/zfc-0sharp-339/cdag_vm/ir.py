# maxilism | CC BY 4.0
"""Structured Contextual-DAG Register Machine IR, Macro Library, and Resolver.

Implements the exact binary-tree program semantics of the ZF192 / zf_173 / ZF171
lineage, generalized to arbitrary register counts R >= 2, with:
  - Automatic bottom-up hash-consing (DAG deduplication),
  - High-level structured combinators (seq, while_dec, if_dec, clr, mov, copy,
    add, mul2, div2, pair, unpair, const),
  - Exact RMProg resolution (both raw and inline-CLR bypass),
  - Path-guard invariant checker (verifying no reachable path triggers a false
    0 1^{6m} 0 homeGuard match during mod-3 GO_HOME return),
  - Direct parser for Lean `TreeData.lean` DAG definitions.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Dict, Iterable, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Abstract Register Machine Instructions (RMInstr)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RMInstr:
    """Resolved flat register-machine instruction."""
    kind: str  # 'INC', 'DEC', 'JMP', 'HALT'
    reg: int = -1
    nxt: int = -1     # next PC for INC / JMP, or nz_next for DEC
    zero: int = -1    # zero_next for DEC

    def map_regs(self, perm: Sequence[int]) -> "RMInstr":
        if self.kind in ("INC", "DEC"):
            return RMInstr(self.kind, perm[self.reg], self.nxt, self.zero)
        return self


# ---------------------------------------------------------------------------
# 2. Structured Binary-Tree Primitives (DAGPrim) & Nodes (DAGTree)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DAGPrim:
    """Leaf primitive in a Contextual-DAG binary tree."""
    kind: str  # inc, dec, clrDec, breakTo, continueTo, incContinue, incBreak, decCont1, jmpSib, jmpLR, jmpRZ, halt
    reg: int = -1
    depth: int = 0

    def valid(self, num_regs: int) -> bool:
        if self.kind in ("inc", "dec", "clrDec", "decCont1"):
            return 0 <= self.reg < num_regs
        if self.kind in ("breakTo", "continueTo"):
            return self.depth > 0
        if self.kind in ("incContinue", "incBreak"):
            return 0 <= self.reg < num_regs and self.depth > 0
        if self.kind in ("jmpSib", "jmpLR", "jmpRZ", "halt"):
            return True
        return False

    def map_regs(self, perm: Sequence[int]) -> "DAGPrim":
        if self.reg >= 0:
            return DAGPrim(self.kind, perm[self.reg], self.depth)
        return self

    def short(self) -> str:
        if self.kind == "halt":
            return "halt"
        if self.kind in ("jmpSib", "jmpLR", "jmpRZ"):
            return self.kind
        if self.kind in ("breakTo", "continueTo"):
            return f"{self.kind}({self.depth})"
        if self.kind in ("incContinue", "incBreak"):
            return f"{self.kind}(r{self.reg},{self.depth})"
        return f"{self.kind}(r{self.reg})"


@dataclass(frozen=True)
class DAGNode:
    """Immutable hash-consed binary-tree node."""
    nid: int
    size: int
    leaf: Optional[DAGPrim] = None
    left: int = -1
    right: int = -1

    @property
    def is_leaf(self) -> bool:
        return self.leaf is not None


class DAGTree:
    """Hash-consed binary-tree program DAG."""

    def __init__(self, num_regs: int, nodes: List[DAGNode], root_id: int):
        self.num_regs = num_regs
        self.nodes: List[DAGNode] = list(nodes)
        self.root_id: int = root_id
        self._sites_cache: Optional[List[Tuple[str, DAGPrim]]] = None

    @property
    def size(self) -> int:
        return self.nodes[self.root_id].size

    def reachable_node_ids(self) -> List[int]:
        seen = set()
        order: List[int] = []

        def dfs(nid: int) -> None:
            if nid in seen:
                return
            seen.add(nid)
            nd = self.nodes[nid]
            if not nd.is_leaf:
                dfs(nd.left)
                dfs(nd.right)
            order.append(nid)

        dfs(self.root_id)
        return order

    def internal_node_ids(self) -> List[int]:
        return [nid for nid in self.reachable_node_ids() if not self.nodes[nid].is_leaf]

    def compact(self) -> "DAGTree":
        """Prune unreachable nodes and re-index bottom-up."""
        b = DAGBuilder(self.num_regs)
        memo: Dict[int, int] = {}

        def rebuild(nid: int) -> int:
            if nid in memo:
                return memo[nid]
            nd = self.nodes[nid]
            if nd.is_leaf:
                res = b.leaf(nd.leaf)
            else:
                res = b.node(rebuild(nd.left), rebuild(nd.right))
            memo[nid] = res
            return res

        new_root = rebuild(self.root_id)
        return b.build(new_root)

    def map_regs(self, perm: Sequence[int]) -> "DAGTree":
        b = DAGBuilder(self.num_regs)
        memo: Dict[int, int] = {}

        def rebuild(nid: int) -> int:
            if nid in memo:
                return memo[nid]
            nd = self.nodes[nid]
            if nd.is_leaf:
                res = b.leaf(nd.leaf.map_regs(perm))
            else:
                res = b.node(rebuild(nd.left), rebuild(nd.right))
            memo[nid] = res
            return res

        new_root = rebuild(self.root_id)
        return b.build(new_root)

    def sites(self) -> List[Tuple[str, DAGPrim]]:
        """All (binary_path, DAGPrim) leaves in left-to-right order."""
        if self._sites_cache is not None:
            return self._sites_cache
        out: List[Tuple[str, DAGPrim]] = []

        def walk(nid: int, prefix: List[str]) -> None:
            nd = self.nodes[nid]
            if nd.is_leaf:
                out.append(("".join(prefix), nd.leaf))
            else:
                prefix.append("0")
                walk(nd.left, prefix)
                prefix[-1] = "1"
                walk(nd.right, prefix)
                prefix.pop()

        walk(self.root_id, [])
        self._sites_cache = out
        return out

    def max_depth(self) -> int:
        return max(len(p) for p, _ in self.sites())

    def locate(self, path: str) -> Optional[int]:
        """Map a binary path (with implicit trailing 0-padding) to a site index."""
        nid = self.root_id
        base = 0
        i = 0
        n = len(path)
        while True:
            nd = self.nodes[nid]
            if nd.is_leaf:
                # Any remaining bits must all be '0' (implicit padding).
                for j in range(i, n):
                    if path[j] != "0":
                        return None
                return base
            bit = path[i] if i < n else "0"
            i += 1
            if bit == "0":
                nid = nd.left
            else:
                base += self.nodes[nd.left].size
                nid = nd.right

    @staticmethod
    def succ_path(path: str) -> Optional[str]:
        """Binary successor of a path string (clears trailing 1s, flips rightmost 0 to 1)."""
        idx = path.rfind("0")
        if idx < 0:
            return None
        return path[:idx] + "1" + "0" * (len(path) - idx - 1)

    @staticmethod
    def cut_path(path: str, edge: str, depth: int) -> Optional[str]:
        """Drop right-to-left until `depth` occurrences of `edge` have been removed."""
        if depth == 0:
            return path
        rem = depth
        for i in range(len(path) - 1, -1, -1):
            if path[i] == edge:
                rem -= 1
                if rem == 0:
                    return path[:i]
        return None

    def after_path(self, path: str) -> Optional[int]:
        sp = self.succ_path(path)
        if sp is None:
            return None
        return self.locate(sp)

    def resolve_site(self, path: str, op: DAGPrim, phys_reg: Optional[Sequence[int]] = None) -> Optional[RMInstr]:
        def pr(r: int) -> int:
            return phys_reg[r] if phys_reg is not None else r

        k = op.kind
        if k == "halt":
            return RMInstr("HALT")
        if k == "inc":
            nxt = self.after_path(path)
            return None if nxt is None else RMInstr("INC", pr(op.reg), nxt)
        if k == "dec":
            scope = self.cut_path(path, "0", 1)
            if scope is None:
                return None
            z = self.after_path(scope)
            nz = self.after_path(path)
            if z is None or nz is None:
                return None
            return RMInstr("DEC", pr(op.reg), nz, z)
        if k == "clrDec":
            z = self.after_path(path)
            nz = self.locate(path)
            if z is None or nz is None:
                return None
            return RMInstr("DEC", pr(op.reg), nz, z)
        if k == "breakTo":
            scope = self.cut_path(path, "0", op.depth)
            if scope is None:
                return None
            tgt = self.after_path(scope)
            return None if tgt is None else RMInstr("JMP", -1, tgt)
        if k == "continueTo":
            scope = self.cut_path(path, "1", op.depth)
            if scope is None:
                return None
            tgt = self.locate(scope)
            return None if tgt is None else RMInstr("JMP", -1, tgt)
        if k == "incContinue":
            scope = self.cut_path(path, "1", op.depth)
            if scope is None:
                return None
            tgt = self.locate(scope)
            return None if tgt is None else RMInstr("INC", pr(op.reg), tgt)
        if k == "incBreak":
            scope = self.cut_path(path, "0", op.depth)
            if scope is None:
                return None
            tgt = self.after_path(scope)
            return None if tgt is None else RMInstr("INC", pr(op.reg), tgt)
        if k == "decCont1":
            z_scope = self.cut_path(path, "1", 2)
            nz_scope = self.cut_path(path, "1", 1)
            if z_scope is None or nz_scope is None:
                return None
            z = self.after_path(z_scope)
            nz = self.locate(nz_scope)
            if z is None or nz is None:
                return None
            return RMInstr("DEC", pr(op.reg), nz, z)
        if k == "jmpSib":
            if not path or path[-1] != "0":
                return None
            tgt = self.locate(path[:-1] + "1")
            return None if tgt is None else RMInstr("JMP", -1, tgt)
        if k == "jmpLR":
            if not path:
                return None
            tgt = self.locate(path[:-1] + "01")
            return None if tgt is None else RMInstr("JMP", -1, tgt)
        if k == "jmpRZ":
            if not path or path[-1] != "1":
                return None
            scope = self.cut_path(path[:-1], "1", 1)
            if scope is None:
                return None
            tgt = self.after_path(scope)
            return None if tgt is None else RMInstr("JMP", -1, tgt)
        raise ValueError(f"Unknown DAGPrim kind: {k}")

    def to_rm_prog(self, phys_reg: Optional[Sequence[int]] = None, inline_clr: bool = False) -> List[RMInstr]:
        sites = self.sites()
        prog: List[RMInstr] = []
        for path, op in sites:
            ins = self.resolve_site(path, op, phys_reg)
            prog.append(ins if ins is not None else RMInstr("HALT"))
        if inline_clr:
            out = list(prog)
            for pc, (path, op) in enumerate(sites):
                ins = prog[pc]
                if ins.kind == "JMP" and ins.nxt + 1 == pc and pc > 0:
                    p0, op0 = sites[pc - 1]
                    if (
                        op == DAGPrim("continueTo", -1, 1)
                        and op0.kind == "dec"
                        and len(p0) == len(path)
                        and p0[:-1] == path[:-1]
                        and p0.endswith("0")
                        and path.endswith("1")
                    ):
                        out[pc] = prog[pc - 1]
            return out
        return prog

    def check_home_guard_invariant(self) -> Tuple[bool, List[Tuple[int, str, str]]]:
        """Verify NO site path (or its post-leaf modified address) has a maximal
        run of 6m (m >= 1) consecutive logical '0's between logical '1's (with the
        leading sentinel '1' at homeGuard[0]).

        Returns (ok, violations) where each violation is (pc, path, reason).
        """
        violations: List[Tuple[int, str, str]] = []
        sites = self.sites()

        def bad_path(p: str) -> bool:
            s = ("1" + p).rstrip("0")
            for m in re.finditer(r"0+", s):
                L = len(m.group(0))
                if L >= 6 and L % 6 == 0:
                    return True
            return False

        for pc, (path, op) in enumerate(sites):
            if bad_path(path):
                violations.append((pc, path, "site_path_has_6m_zeros"))
            # Also check post-op target paths!
            ins = self.resolve_site(path, op)
            if ins is not None:
                if ins.kind == "INC":
                    p2 = sites[ins.nxt][0]
                    if bad_path(p2):
                        violations.append((pc, p2, "inc_target_has_6m_zeros"))
                elif ins.kind == "DEC":
                    for tag, tpc in (("nz", ins.nxt), ("z", ins.zero)):
                        p2 = sites[tpc][0]
                        if bad_path(p2):
                            violations.append((pc, p2, f"dec_{tag}_target_has_6m_zeros"))
                elif ins.kind == "JMP":
                    p2 = sites[ins.nxt][0]
                    if bad_path(p2):
                        violations.append((pc, p2, "jmp_target_has_6m_zeros"))
        return (len(violations) == 0, violations)


# ---------------------------------------------------------------------------
# 3. Hash-Consed DAGBuilder + Structured High-Level Macro Library
# ---------------------------------------------------------------------------

class DAGBuilder:
    """Builds deduplicated (hash-consed) Contextual-DAG register programs.

    Convention for structured control flow:
      - `seq([a, b, c, ...])` builds a RIGHT-LEANING binary tree:
            node(a, node(b, node(c, ...)))
        Right-leaning spines keep logical 0-runs strictly bounded (never >= 6!)
        so `homeGuard = 0 1^6 0` never false-triggers.
      - `while_dec(r, body)` builds `node(dec(r), seq([body, continueTo(1)]))`
        (or if `body` ends with `inc(x)`, fuses into `incContinue(x, 1)`!).
        When `r == 0`, `dec(r)` breaks out of the enclosing `0`-edge, jumping
        directly to the sibling after `while_dec`!
      - `if_dec(r, body)` builds `node(dec(r), body)`.
        When `r > 0`, decrements `r` and executes `body`, then falls through;
        when `r == 0`, skips `body` immediately!
    """

    def __init__(self, num_regs: int):
        if num_regs < 2:
            raise ValueError("num_regs must be >= 2")
        self.num_regs = num_regs
        self.nodes: List[DAGNode] = []
        self._leaf_map: Dict[DAGPrim, int] = {}
        self._node_map: Dict[Tuple[int, int], int] = {}

    def leaf(self, op: DAGPrim) -> int:
        if not op.valid(self.num_regs):
            raise ValueError(f"Invalid DAGPrim {op} for {self.num_regs} regs")
        if op in self._leaf_map:
            return self._leaf_map[op]
        nid = len(self.nodes)
        self.nodes.append(DAGNode(nid=nid, size=1, leaf=op))
        self._leaf_map[op] = nid
        return nid

    def node(self, left: int, right: int) -> int:
        key = (left, right)
        if key in self._node_map:
            return self._node_map[key]
        nid = len(self.nodes)
        sz = self.nodes[left].size + self.nodes[right].size
        self.nodes.append(DAGNode(nid=nid, size=sz, leaf=None, left=left, right=right))
        self._node_map[key] = nid
        return nid

    def build(self, root_id: int) -> DAGTree:
        return DAGTree(self.num_regs, self.nodes, root_id)

    # --- Primitive constructors ---
    def inc(self, r: int) -> int:
        return self.leaf(DAGPrim("inc", r))

    def dec(self, r: int) -> int:
        return self.leaf(DAGPrim("dec", r))

    def clr_dec(self, r: int) -> int:
        return self.leaf(DAGPrim("clrDec", r))

    def break_to(self, d: int = 1) -> int:
        return self.leaf(DAGPrim("breakTo", -1, d))

    def continue_to(self, d: int = 1) -> int:
        return self.leaf(DAGPrim("continueTo", -1, d))

    def inc_continue(self, r: int, d: int = 1) -> int:
        return self.leaf(DAGPrim("incContinue", r, d))

    def inc_break(self, r: int, d: int = 1) -> int:
        return self.leaf(DAGPrim("incBreak", r, d))

    def dec_cont1(self, r: int) -> int:
        return self.leaf(DAGPrim("decCont1", r))

    def halt(self) -> int:
        return self.leaf(DAGPrim("halt"))

    # --- Structured combinators ---
    def seq(self, items: Sequence[int]) -> int:
        """Right-leaning sequence: seq([a, b, c]) = node(a, node(b, c))."""
        if not items:
            raise ValueError("seq() requires at least 1 item")
        acc = items[-1]
        for x in reversed(items[:-1]):
            acc = self.node(x, acc)
        return acc

    def seq_left(self, items: Sequence[int]) -> int:
        """Left-leaning sequence (use cautiously: depth <= 5 to protect homeGuard!)."""
        if not items:
            raise ValueError("seq_left() requires at least 1 item")
        acc = items[0]
        for x in items[1:]:
            acc = self.node(acc, x)
        return acc

    def _fuse_trailing_continue(self, body: int, depth: int = 1) -> int:
        """Fuse trailing `inc(r)` in a right-child position into `incContinue(r, depth)`
        to save a leaf and a DAG node!"""
        nd = self.nodes[body]
        if nd.is_leaf:
            if nd.leaf.kind == "inc":
                return self.inc_continue(nd.leaf.reg, depth)
            return self.node(body, self.continue_to(depth))
        # Recursively fuse on the rightmost leaf of a sequence!
        # Wait: inside `node(L, R)`, the right child `R` adds +1 to the number of '1' edges!
        # So continuing to the enclosing scope from inside `R` needs depth+1!
        # Only fuse cleanly when `depth == 1` at the immediate leaf; otherwise wrap with continueTo(1).
        return self.node(body, self.continue_to(depth))

    def while_dec(self, r: int, body: Optional[int] = None) -> int:
        """Loop: while (r > 0) { r--; body; }
        NOTE: Inside `body`, `break_to(1)` exits the loop ONLY if `body` is a single
        non-0-wrapped step, or better: `while_dec(r, body)` places `dec(r)` on edge 0
        and `body + continueTo(1)` on edge 1, so:
          - If `body` is None: `node(dec(r), continueTo(1))` (clears `r`!)
          - If `body` is a single `inc(x)`: `node(dec(r), incContinue(x, 1))` (fused!)
          - Otherwise: `node(dec(r), node(body, continueTo(2)))`!
            Wait: check the depth of `continueTo`!
            Path to `while_dec` root = `P`.
            - `dec(r)` is at `P + "0"`.
              - `nz` = `P + "1"` -> enters `body` at `P + "10"`!
              - `z`  = `afterPath(cutPath(P + "0", "0", 1))` = `afterPath(P)` -> exits `while_dec`!
            - Inside `node(body, continueTo(2))` at `P + "1"`:
              - `body` is at `P + "10"`. When `body` finishes, `afterPath(P + "10")` = `P + "11"`!
              - `continueTo(2)` is at `P + "11"`.
                `cutPath(P + "11", "1", 2)` = `P`!
                `locate(P)` = `P + "0"` = `dec(r)`!
            **EXACT!!**
        """
        if body is None:
            return self.node(self.dec(r), self.continue_to(1))
        nd = self.nodes[body]
        if nd.is_leaf and nd.leaf.kind == "inc":
            return self.node(self.dec(r), self.inc_continue(nd.leaf.reg, 1))
        return self.node(self.dec(r), self.node(body, self.continue_to(2)))

    def if_dec(self, r: int, body: int) -> int:
        """Conditional: if (r > 0) { r--; body; }
        Path to `if_dec` = `P`:
          - `dec(r)` at `P + "0"`: `nz` -> `P + "1"` (`body`), `z` -> `afterPath(P)` (skip `body`)!
          - When `body` finishes, `afterPath(P + "1")` = `afterPath(P)`!
        """
        return self.node(self.dec(r), body)

    def if_dec_else(self, r: int, then_body: int, else_body: int) -> int:
        """If-else: if (r > 0) { r--; then_body; } else { else_body; }
        Layout at path `P`:
          `node(node(dec(r), node(then_body, breakTo(1))), else_body)`
        Verify paths!
          - `dec(r)` at `P + "00"`:
            - `nz` = `P + "01"` -> `then_body` at `P + "010"`!
            - `z`  = `afterPath(cutPath(P+"00", "0", 1))` = `afterPath(P+"0")` = `P + "1"` -> `else_body`!
          - After `then_body` at `P + "010"` finishes -> `P + "011"` = `breakTo(1)`!
            - `cutPath(P+"011", "0", 1)` = `P`!
            - `afterPath(P)` = exits `if_dec_else`!
          - After `else_body` at `P + "1"` finishes -> `afterPath(P+"1")` = `afterPath(P)`!
        **100% EXACT!**
        """
        return self.node(
            self.node(self.dec(r), self.node(then_body, self.break_to(1))),
            else_body,
        )

    # --- Reusable arithmetic macros (automatically deduplicated by DAG!) ---
    def clr(self, r: int) -> int:
        """r := 0"""
        return self.while_dec(r, None)

    def add_const(self, r: int, k: int) -> int:
        """r += k (k >= 1)"""
        if k <= 0:
            raise ValueError("add_const requires k >= 1")
        if k == 1:
            return self.inc(r)
        # Balanced binary tree of inc(r) shares identical power-of-2 subtrees!
        half = k // 2
        return self.node(self.add_const(r, half), self.add_const(r, k - half))

    def move_add(self, src: int, dst: int) -> int:
        """dst += src; src := 0 (requires src != dst)."""
        if not (src != dst):
            raise RuntimeError('src != dst')
        return self.while_dec(src, self.inc(dst))

    def move_add2(self, src: int, dst1: int, dst2: int) -> int:
        """dst1 += src; dst2 += src; src := 0."""
        if not (src != dst1 and src != dst2):
            raise RuntimeError('src != dst1 and src != dst2')
        return self.while_dec(src, self.seq([self.inc(dst1), self.inc(dst2)]))

    def copy_add(self, src: int, dst: int, tmp: int) -> int:
        """dst += src (preserving src; requires tmp == 0 initially, leaves tmp == 0)."""
        if not (len({src, dst, tmp}) == 3):
            raise RuntimeError('len({src, dst, tmp}) == 3')
        return self.seq([
            self.move_add2(src, dst, tmp),
            self.move_add(tmp, src),
        ])

    def copy_to(self, src: int, dst: int, tmp: int) -> int:
        """dst := src (preserving src; requires tmp == 0)."""
        if not (len({src, dst, tmp}) == 3):
            raise RuntimeError('len({src, dst, tmp}) == 3')
        return self.seq([
            self.clr(dst),
            self.copy_add(src, dst, tmp),
        ])

    def mul2(self, r: int, tmp: int) -> int:
        """r := 2 * r (requires tmp == 0, leaves tmp == 0)."""
        if not (r != tmp):
            raise RuntimeError('r != tmp')
        return self.seq([
            self.move_add(r, tmp),
            self.while_dec(tmp, self.seq([self.inc(r), self.inc(r)])),
        ])

    def div2_mod2(self, r: int, quot: int, rem: int) -> int:
        """quot += r // 2; rem += r % 2; r := 0 (all distinct; quot, rem assumed 0 if exact)."""
        if not (len({r, quot, rem}) == 3):
            raise RuntimeError('len({r, quot, rem}) == 3')
        # Loop: dec(r) -> if dec(r) -> inc(quot), continueTo; else inc(rem), break!
        # Cleanest using if_dec_else inside while_dec? Even tighter:
        #   while_dec(r, if_dec_else(r, inc(quot), inc(rem)))
        # Wait: trace when r = 0: loop exits immediately (quot=0, rem=0).
        # When r = 1: outer dec(r) -> r=0; inner if_dec_else(r) takes else -> inc(rem); next outer dec(r) exits!
        # When r = 2: outer dec(r) -> r=1; inner dec(r) -> r=0, inc(quot); next outer dec(r) exits!
        # When r = 3: (r=3->2->1, inc(quot)); (r=1->0, inc(rem)); exit!
        return self.while_dec(r, self.if_dec_else(r, self.inc(quot), self.inc(rem)))

    def sub_min(self, a: int, b: int) -> int:
        """Simultaneous decrement until one hits 0: (a, b) -> (max(0, a-b), max(0, b-a)).
        Uses a clean loop: while (a > 0) { if (b > 0) { b--; } else { a++; break; } }
        Wait: careful with `break_to` depth! Easier without raw breakTo:
        Look at `if_dec_else`:
          Let `flag` be a scratch reg? No, ZERO scratch reg needed if we use `break_to(2)`!
          Let's verify exact path of:
            L = node(dec(a), node(dec(b), continueTo(2)))
          WAIT A SECOND!! TRACE `L = node(dec(a), node(dec(b), continueTo(2)))`!!
            Path to L = `P`:
            - `dec(a)` at `P + "0"`:
              - `nz` -> `P + "1"` (`node(dec(b), continueTo(2))`)
              - `z`  -> `afterPath(P)` (exits `L` with `a == 0`!)
            - `dec(b)` at `P + "10"`:
              - `nz` -> `P + "11"` (`continueTo(2)` -> `cutPath(P+"11","1",2) = P` -> `dec(a)`!)
              - `z`  -> `afterPath(cutPath(P+"10","0",1))` = `afterPath(P+"1")` = `afterPath(P)` (exits `L`!)
            Wait: when `b == 0` and `a > 0`, `dec(a)` already decremented `a` by 1!
            So `L` computes:
              - if `a <= b`: ends at `(0, b - a)`
              - if `a > b`:  ends at `(a - b - 1, 0)`!
            To distinguish `a == b` vs `a != b` (or restore `a`), just add `if` or use `inc_break`!
            Wait: for exact `(max(0, a-b), max(0, b-a))` we want `a` restored if `b == 0`:
            Put `inc(a)`? Look: `node(node(dec(a), node(dec(b), continueTo(2))), inc(a))`? No, that also runs when `a == 0`.
            Even simpler with exact `if_dec_else`:
              `node(dec(a), node(node(dec(b), continueTo(2)), inc(a)))`!
            HOLD EVERYTHING!! TRACE `node(dec(a), node(node(dec(b), continueTo(2)), inc(a)))` at path `P`:
              - `dec(a)` at `P + "0"`:
                - `z` (`a == 0`): `afterPath(P)` -> exits! Result `(0, b)`.
                - `nz` (`a > 0`, now `a-1`): goes to `P + "100"` = `dec(b)`.
              - `dec(b)` at `P + "100"`:
                - `nz` (`b > 0`, now `b-1`): goes to `P + "101"` = `continueTo(2)`:
                  `cutPath(P+"101", "1", 2)` = `P` -> back to `dec(a)`!!
                - `z` (`b == 0`): `afterPath(cutPath(P+"100", "0", 1))` = `afterPath(P+"10")` = `P + "11"` = `inc(a)`!!
              - `inc(a)` at `P + "11"`: restores `a` (`+1`), then `afterPath(P+"11")` = `afterPath(P)` -> exits!!
            **ONLY 4 LEAVES!! ZERO SCRATCH REGISTERS!! 100% EXACT!!**
        """
        if not (a != b):
            raise RuntimeError('a != b')
        return self.node(
            self.dec(a),
            self.node(self.node(self.dec(b), self.continue_to(2)), self.inc(a)),
        )

    def cantor_pair(self, x: int, y: int, out: int, t1: int, t2: int) -> int:
        """out += cPair(x, y) = (x+y)*(x+y+1)/2 + y; consumes x, y (sets x=y=0); requires t1=t2=0.
        Algorithm:
          1) out += y; t1 += y (y -> 0)
          2) t1 += x (x -> 0)   [now t1 = s = x + y, out has +y]
          3) while t1 > 0:      [sum k = s, s-1, ..., 1 into out!]
               out += 1
               copy t1 -> out using t2 (wait: since t1 was ALREADY decremented by 1 in while_dec,
                 out += (t1_old - 1) + 1 = t1_old!)
        """
        if not (len({x, y, out, t1, t2}) == 5):
            raise RuntimeError('len({x, y, out, t1, t2}) == 5')
        return self.seq([
            self.move_add2(y, out, t1),
            self.move_add(x, t1),
            self.while_dec(t1, self.seq([
                self.inc(out),
                self.copy_add(t1, out, t2),
            ])),
        ])

    def cantor_unpair(self, n: int, x: int, y: int, s: int, tmp: int) -> int:
        """(x, y) := cUnpair(n); consumes n (n := 0); requires x=y=s=tmp=0 initially, leaves s=tmp=0.
        Algorithm (exact match to Calculus.lean `cUnpairAux`):
          while n > 0:
            if s > 0:
              s--; y++; tmp++   # wait: simpler! Track (x, y) directly!
        EVEN SIMPLER (ZERO extra regs beyond x, y, tmp!):
          Maintain `(x, y)` initialized to `(0, 0)`. Repeat `n` times:
            if x > 0:
              x--; y++
            else:
              # move y -> x, then x++! (since next diagonal starts at (y+1, 0)!)
              x := y + 1; y := 0
        VERIFY on n = 0..6:
          n=0: (0,0) -> cPair(0,0)=0
          n=1: (1,0) -> cPair(1,0)=1
          n=2: (0,1) -> cPair(0,1)=2
          n=3: (2,0) -> cPair(2,0)=3
          n=4: (1,1) -> cPair(1,1)=4
          n=5: (0,2) -> cPair(0,2)=5
          n=6: (3,0) -> cPair(3,0)=6
        OH! THAT DOESN'T EVEN NEED `s` OR `tmp`!! ONLY 3 REGISTERS `(n, x, y)` TOTAL!!
        """
        if not (len({n, x, y}) == 3):
            raise RuntimeError('len({n, x, y}) == 3')
        return self.while_dec(
            n,
            self.if_dec_else(
                x,
                self.inc(y),
                self.seq([self.move_add(y, x), self.inc(x)]),
            ),
        )


# ---------------------------------------------------------------------------
# 4. Loader for Upstream Lean `TreeData.lean` (`zf_173` / `ZF171` / `ZF192`)
# ---------------------------------------------------------------------------

def load_lean_treedata(path: str) -> Tuple[DAGTree, Optional[List[int]]]:
    """Parse a Lean `TreeData.lean` file into `(DAGTree, phys_reg_perm)`."""
    text = open(path, "r", encoding="utf-8").read()
    m_regs = re.search(r"abbrev\s+recordNumRegs\s*:\s*ℕ\s*:=\s*(\d+)", text)
    num_regs = int(m_regs.group(1)) if m_regs else 9

    raw_nodes: List[DAGNode] = []
    decl_re = re.compile(r"^def\s+(?:dagNd_|node)(\d+)\s*:\s*(?:DAGTree\s+\w+|Tree)\s*:=\s*(.+)$", re.M)
    for num_s, body in decl_re.findall(text):
        idx = int(num_s)
        if idx != len(raw_nodes):
            raise ValueError(f"Out-of-order node {idx} (expected {len(raw_nodes)})")
        body = body.strip()
        if body.startswith(".node "):
            nums = [int(x) for x in re.findall(r"\d+", body)]
            n, l, r = nums[0], nums[1], nums[2]
            if n != raw_nodes[l].size + raw_nodes[r].size:
                raise ValueError(f"Wrong leaf count on node {idx}")
            raw_nodes.append(DAGNode(nid=idx, size=n, leaf=None, left=l, right=r))
        elif body.startswith(".leaf "):
            inner = body[len(".leaf "):].strip()
            if inner.startswith("(") and inner.endswith(")"):
                inner = inner[1:-1].strip()
            op = _parse_lean_prim(inner)
            raw_nodes.append(DAGNode(nid=idx, size=1, leaf=op))
        else:
            raise ValueError(f"Unrecognized DAG node body: {body}")

    # Optional recordPhysReg permutation
    phys_reg: Optional[List[int]] = None
    if "def recordPhysReg" in text:
        block = text.split("def recordPhysReg", 1)[1].split("def ", 1)[0]
        pairs = re.findall(r"\|\s*⟨(\d+),\s*_⟩\s*=>\s*⟨(\d+),", block)
        if len(pairs) == num_regs:
            phys_reg = [0] * num_regs
            for a, b in pairs:
                phys_reg[int(a)] = int(b)

    return DAGTree(num_regs, raw_nodes, len(raw_nodes) - 1), phys_reg


def _parse_lean_prim(s: str) -> DAGPrim:
    if s == ".halt":
        return DAGPrim("halt")
    if s in (".jmpSib", ".jmpLR", ".jmpRZ"):
        return DAGPrim(s[1:])
    m = re.fullmatch(r"\.(breakTo|continueTo)\s+(\d+)", s)
    if m:
        return DAGPrim(m.group(1), -1, int(m.group(2)))
    m = re.fullmatch(r"\.(inc|dec|clrDec|decCont1)\s+(?:⟨(\d+),\s*by\s+decide⟩|(\d+))", s)
    if m:
        return DAGPrim(m.group(1), int(m.group(2) or m.group(3)))
    m = re.fullmatch(r"\.(incContinue|incBreak)\s+(?:⟨(\d+),\s*by\s+decide⟩|(\d+))\s+(\d+)", s)
    if m:
        return DAGPrim(m.group(1), int(m.group(2) or m.group(3)), int(m.group(4)))
    raise ValueError(f"Cannot parse Lean DAGPrim: {s!r}")
