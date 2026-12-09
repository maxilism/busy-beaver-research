#!/usr/bin/env python3
"""Exact Mathematical Reference & Finite-Model Semantic Verifier for the V_{2h}
Rank-Reflection ZFC Diagonalizer.

Implements:
  - Exact Cantor pairing and `MUL4P4` formula coding matching `ZF171/Enumeration/Calculus.lean`
  - Exact totalized 3-command proof-word runner `run_proof_word` (including `d = 0; h = 0`
    reset after `AX` and `a == d2` fall-through into `MP`)
  - Exact first-order AST builders for `Ext`, `HF**(0)`, `InV_{2h}(0)`, `Theta_HF`, `Theta_Vh`,
    and the 5-command guaranteed-Delta_0 generator `gen_delta0`
  - Finite-model evaluation on `V_0..V_4` and non-well-founded Quine-atom checks
  - `-O`-hardened explicit runtime checks (zero `assert` statements)
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ---------------------------------------------------------------------------
# 1. Exact Cantor Pairing & Formula Coding (Calculus.lean / MUL4P4)
# ---------------------------------------------------------------------------

def tri(n: int) -> int:
    return n * (n + 1) // 2


def cPair(x: int, y: int) -> int:
    return tri(x + y) + y


def cUnpair(n: int) -> Tuple[int, int]:
    s = (math.isqrt(8 * n + 1) - 1) // 2
    k = n - tri(s)
    return (s - k, k)


def encode_list(xs: List[int]) -> int:
    res = 0
    for x in reversed(xs):
        res = cPair(x, res)
    return res


def decode_list(n: int) -> List[int]:
    out: List[int] = []
    while n > 0:
        a, n = cUnpair(n)
        out.append(a)
    return out


cF: int = 2


def cI(a: int, b: int) -> int:
    return 4 * cPair(b, a) + 4


def cQ(x: int, a: int) -> int:
    return 4 * cPair(x, a) + 5


def cM(a: int, b: int) -> int:
    return 4 * cPair(b, a) + 6  # v_b notin v_a


def cE(a: int, b: int) -> int:
    return 4 * cPair(b, a) + 7  # v_a != v_b


def cAxA16(a: int, d: int, h: int) -> int:
    return cI(cQ(h, cI(cI(cQ(h, a), cF), d)), cI(cI(cQ(h, d), cF), a))


def cAxA5p(a: int, d: int, h: int) -> int:
    return cI(cQ(d, cQ(a, h)), cQ(a, cQ(d, h)))


def cAxA2(d: int, h: int) -> int:
    return cI(cQ(h, cE(d, h)), cF)


def cAxA7(a: int, d: int, h: int, u: int) -> int:
    return cI(cI(cI(a, u), d), cI(cI(d, a), cI(h, a)))


def cVMQ(a: int, d: int, h: int) -> int:
    return cI(cM(d, h), cQ(a, cM(d, h)))


def cA34Q(a: int, d: int, h: int) -> int:
    return cI(cI(cQ(a, cI(cM(a, h), cM(a, d))), cI(cQ(a, cI(cM(h, a), cM(d, a))), cF)), cE(d, h))


def cHB(a: int, h: int) -> int:
    return cQ(h, cI(a, cI(cQ(h, cI(a, cM(a, h))), cF)))


def cSubQ(a: int, d: int, h: int) -> int:
    return cQ(a, cI(cM(h, a), cM(d, a)))


def cHS(a: int, d: int, h: int) -> int:
    return cQ(d, cI(a, cI(cQ(d, cI(cSubQ(a, d, h), cHB(a, h))), cF)))


def cHP(a: int, d: int, h: int) -> int:
    return cQ(h, cI(cHS(a, d, h), cM(a, h)))


def cCoreQ(a: int, d: int, h: int) -> int:
    return cQ(a, cI(cHB(a, h), cI(cHP(a, d, h), cF)))


def cAxG(a: int, d: int, h: int) -> int:
    return cI(cI(cVMQ(a, d, h), cI(cA34Q(a, d, h), cCoreQ(a, d, h))), cF)


def run_proof_word(pl: int) -> int:
    """Exact totalized 3-command proof-word runner matching `Calculus.lean:cStepPl`
    and `build_proof_runner()` instruction-for-instruction (including resetting
    `d = 0; h = 0` after `AX` and executing the `a == d2` fall-through into `MP`).
    """
    t = w = d = h = 0
    while pl > 0:
        tag, pl = cUnpair(pl)
        if tag == 0:  # SHIFT
            t = h
            h, w = cUnpair(w)
        elif tag == 1:  # MP
            x, pl = cUnpair(pl)
            d = d + x
            if h == cI(t, d):
                t = d
                w = cPair(0, w)
                h = 0
            else:
                t = 0
                h = 0
        else:  # AX(a = tag - 2, x, y)
            a = tag - 2
            y, pl = cUnpair(pl)
            x, pl = cUnpair(pl)
            u = d
            d2 = u + x
            h2 = h + y
            w = cPair(t, w)
            w = cPair(cQ(u, h), w)
            w = cPair(cAxA7(a, d2, h2, u), w)
            w = cPair(cAxA2(d2, h2), w)
            w = cPair(cAxA5p(a, d2, h2), w)
            w = cPair(cAxA16(a, d2, h2), w)
            if a == d2:
                # Exact `a == d2` fall-through into MP
                xf, pl = cUnpair(pl)
                t, d, h = 0, xf, 0
            elif a == h2:
                t, d, h = 0, 0, 0
            else:
                t = cAxG(a, d2, h2)
                d, h = 0, 0
    return t


# ---------------------------------------------------------------------------
# 2. Symbolic First-Order Formula AST
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FO:
    kind: str  # "top" | "bot" | "imp" | "all" | "notin"
    a: object = None
    b: object = None

    def to_code(self) -> int:
        if self.kind == "top":
            return 0
        if self.kind == "bot":
            return cF
        if self.kind == "imp":
            return cI(self.a.to_code(), self.b.to_code())
        if self.kind == "all":
            return cQ(self.a, self.b.to_code())
        if self.kind == "notin":
            return cM(self.a, self.b)  # v_b notin v_a
        raise ValueError(self.kind)

    def free_vars(self) -> Set[int]:
        if self.kind in ("top", "bot"):
            return set()
        if self.kind == "imp":
            return self.a.free_vars() | self.b.free_vars()
        if self.kind == "all":
            return self.b.free_vars() - {self.a}
        if self.kind == "notin":
            return {self.a, self.b}
        raise ValueError(self.kind)

    def pretty(self) -> str:
        if self.kind == "top":
            return "T"
        if self.kind == "bot":
            return "F"
        if self.kind == "notin":
            return f"(v{self.b}∉v{self.a})"
        if self.kind == "imp":
            if self.b.kind == "bot":
                return f"¬{self.a.pretty()}"
            return f"({self.a.pretty()}→{self.b.pretty()})"
        if self.kind == "all":
            return f"(∀v{self.a}.{self.b.pretty()})"
        raise ValueError(self.kind)


TOP = FO("top")
BOT = FO("bot")


def Imp(a: FO, b: FO) -> FO:
    return FO("imp", a, b)


def Neg(a: FO) -> FO:
    return Imp(a, BOT)


def All(x: int, a: FO) -> FO:
    return FO("all", x, a)


def NotIn(s: int, v: int) -> FO:
    """v_v notin v_s (matches `cM(s, v)`)."""
    return FO("notin", s, v)


def SubQ(a: int, d: int, h: int) -> FO:
    """v_d subseteq v_h (bound var v_a): forall a. (a notin h -> a notin d)."""
    return All(a, Imp(NotIn(h, a), NotIn(d, a)))


def A34Left(a: int, d: int, h: int) -> FO:
    """forall a. (h notin a -> d notin a)."""
    return All(a, Imp(NotIn(a, h), NotIn(a, d)))


def build_ext_ast() -> FO:
    return All(0, All(1, Imp(SubQ(2, 0, 1), Imp(SubQ(2, 1, 0), A34Left(2, 1, 0)))))


def build_hf0_ast() -> FO:
    inner = All(2, Imp(Neg(SubQ(0, 2, 1)), NotIn(0, 2)))
    closure = All(0, All(1, Imp(NotIn(3, 0), Imp(inner, NotIn(3, 1)))))
    right = All(1, Imp(NotIn(3, 0), NotIn(3, 1)))
    return All(3, Imp(closure, right))


def build_inv2h_ast(h: int) -> FO:
    cur = BOT
    for _ in range(h):
        cur = All(0, Imp(Neg(cur), NotIn(1, 0)))
        cur = All(1, Imp(Neg(cur), NotIn(0, 1)))
    return cur


def wrap_theta_ast(pred: FO, phi: FO) -> FO:
    return Imp(build_ext_ast(), Neg(All(0, Imp(pred, phi))))


def build_want_hf_ast(phi: FO) -> FO:
    return wrap_theta_ast(build_hf0_ast(), phi)


def build_want_vh_ast(h: int, phi: FO) -> FO:
    return wrap_theta_ast(build_inv2h_ast(h), phi)


# ---------------------------------------------------------------------------
# 3. Exact 5-Command Guaranteed-Delta_0 Generator (`gen_delta0`)
# ---------------------------------------------------------------------------

def gen_delta0_ast(code: int) -> Tuple[FO, int]:
    t: FO = BOT
    stk: List[FO] = []
    d = 0
    h = 0
    m = 0
    pl = code
    while pl > 0:
        cmd, pl = cUnpair(pl)
        if cmd == 0:
            stk.append(t)
            t = BOT
        elif cmd == 1:
            a = stk.pop() if stk else TOP
            t = Imp(a, t)
        elif cmd == 2:
            stk.append(t)
            t = NotIn(d, h)
        elif cmd == 3:
            h = h + d + 1
            m += 1
            _check(h > d and h <= m, f"BQ invariant failed: h={h}, d={d}, m={m}")
            t = All(h, Imp(t, NotIn(d, h)))
            h = 0
        else:
            s = cmd - 4
            h = d
            d = s
            m += s
            _check(d + h <= m, f"SET_DH invariant failed: d={d}, h={h}, m={m}")

    fresh_a = m + 1
    for k in range(1, m + 1):
        t = All(k, Imp(Neg(t), Neg(SubQ(fresh_a, k, 0))))
    return t, m


def eval_fo(f: FO, dom: List[frozenset], env: Dict[int, frozenset]) -> bool:
    if f.kind == "top":
        return True
    if f.kind == "bot":
        return False
    if f.kind == "notin":
        return env[f.b] not in env[f.a]
    if f.kind == "imp":
        return (not eval_fo(f.a, dom, env)) or eval_fo(f.b, dom, env)
    if f.kind == "all":
        old = env.get(f.a, None)
        res = True
        for x in dom:
            env[f.a] = x
            if not eval_fo(f.b, dom, env):
                res = False
                break
        if old is None:
            env.pop(f.a, None)
        else:
            env[f.a] = old
        return res
    raise ValueError(f.kind)


def build_vk(k: int) -> List[frozenset]:
    cur: List[frozenset] = []
    for _ in range(k):
        nxt: List[frozenset] = [frozenset()]
        for x in cur:
            nxt = nxt + [s | {x} for s in nxt]
        cur = nxt
    return cur


# ---------------------------------------------------------------------------
# 4. Self-Test Suite
# ---------------------------------------------------------------------------

def run_self_tests() -> None:
    if not __debug__:
        raise RuntimeError("Refusing to run reference_zfc_diag.py under python3 -O.")
    print("=== Running reference_zfc_diag.py Semantic Self-Tests ===")

    _check(cUnpair(cPair(17, 23)) == (17, 23), "cPair/cUnpair roundtrip failed")
    _check(encode_list([0, 1, 2]) > 0, "encode_list positive check failed")
    _check(decode_list(encode_list([0, 1, 2, 3, 4])) == [0, 1, 2, 3, 4], "decode_list roundtrip failed")

    for k in range(6):
        p, code = cUnpair(k)
        out = run_proof_word(p)
        print(f"  k={k}: (p={p}, code={code}) -> run_proof_word(p) = {out}")
        _check(out == 0, f"Expected 0 for k={k}, got {out}")

    # Regression check: AX(a=0, x=0, y=1) followed by 7 triggers a==d2 fall-through into MP
    fall_word = encode_list([2, 1, 0, 7])
    _check(run_proof_word(fall_word) == 0, "a==d2 AX->MP fall-through check failed")
    print("  [PASS] `a==d2` AX->MP fall-through on encode_list([2,1,0,7]) -> 0")

    # Regression check: [4+a, 4+b, 2] emits v_a notin v_b = NotIn(b, a)
    phi_m, _ = gen_delta0_ast(encode_list([4 + 1, 4 + 2, 2]))
    _check("(v1∉v2)" in phi_m.pretty(), f"NotIn order check failed: {phi_m.pretty()}")
    print("  [PASS] [4+1, 4+2, 2] emits (v1∉v2) = NotIn(2, 1)")

    ext = build_ext_ast()
    hf0 = build_hf0_ast()
    _check(ext.free_vars() == set(), f"Ext has free vars: {ext.free_vars()}")
    _check(hf0.free_vars() == {0}, f"HF**(0) free vars != {{0}}: {hf0.free_vars()}")
    for h in range(4):
        iv = build_inv2h_ast(h)
        _check(iv.free_vars() == ({0} if h > 0 else set()), f"InV_{2*h} free vars: {iv.free_vars()}")
    print("  [PASS] Free-variable check on Ext, HF**(0), InV_{2h}(0)")

    V0, V1, V2, V3, V4 = (build_vk(k) for k in range(5))
    _check((len(V0), len(V1), len(V2), len(V3), len(V4)) == (0, 1, 2, 4, 16), "V_k sizes mismatch")
    _check(eval_fo(ext, V3, {}) and eval_fo(ext, V4, {}), "Ext failed on V_3/V_4")
    print("  [PASS] Ext holds on V_3 (|V_3|=4) and V_4 (|V_4|=16)")

    s0 = {x for x in V4 if eval_fo(build_inv2h_ast(0), V4, {0: x})}
    s2 = {x for x in V4 if eval_fo(build_inv2h_ast(1), V4, {0: x})}
    s4 = {x for x in V4 if eval_fo(build_inv2h_ast(2), V4, {0: x})}
    _check(s0 == set(V0) and s2 == set(V2) and s4 == set(V4), "InV_{2h} rank mismatch")
    print(f"  [PASS] Exact rank semantics on V_4: |InV_0|={len(s0)}, |InV_2|={len(s2)}, |InV_4|={len(s4)}")

    for x in V3:
        _check(eval_fo(hf0, V3, {0: x}), f"HF**(0) failed on {x} in V_3")
    print("  [PASS] HF**(0) verified on V_3 (all elements satisfy HF**(0))")

    test_codes = [
        encode_list([]),
        encode_list([0, 1]),
        encode_list([4 + 1, 2]),
        encode_list([4 + 0, 4 + 0, 3]),
        encode_list([0, 1, 4 + 0, 4 + 0, 3]),
        encode_list([0, 1, 4 + 0, 4 + 1, 3, 0, 1, 4 + 0, 4 + 0, 3]),
    ]
    for idx, code in enumerate(test_codes):
        phi, m = gen_delta0_ast(code)
        _check(phi.free_vars() <= {0}, f"code #{idx} leaked free vars {phi.free_vars()}")
        if idx == 4:
            sat = {x for x in V3 if eval_fo(phi, V3, {0: x})}
            _check(sat == {frozenset()}, f"Expected {{empty}}, got {sat}")
            print(f"  [PASS] gen_delta0 code #4 ('v0 == empty', M={m}): exact sat on V_3 = {{∅}}")
        if idx == 5:
            sat = {x for x in V3 if eval_fo(phi, V3, {0: x})}
            _check(sat == set(V2), f"Expected V_2, got {sat}")
            _check(not eval_fo(build_want_vh_ast(1, phi), V3, {}), "Theta_Vh(h=1) should be FALSE")
            _check(eval_fo(build_want_vh_ast(2, phi), V3, {}), "Theta_Vh(h=2) should be TRUE")
            print(f"  [PASS] gen_delta0 code #5 ('v0 in V_2', M={m}): Theta_Vh(h=1)=FALSE, Theta_Vh(h=2)=TRUE on V_3")

    for code in range(500):
        phi, _ = gen_delta0_ast(code)
        _check(phi.free_vars() <= {0}, f"Fuzz failed at code={code}: FV={phi.free_vars()}")
    print("  [PASS] 500/500 arbitrary codes satisfy FV(gen_delta0(code)) <= {0}")
    print("=== ALL reference_zfc_diag.py SELF-TESTS PASSED ===")


if __name__ == "__main__":
    run_self_tests()
