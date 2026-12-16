#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Exact MUL6P6 Hilbert Calculus, Symbolic & Numeric AST Decoder, Bytecode Emitter,
and Finite-Model Semantic Verifier for ZF(j) + DC + Reinhardt (Con(ZFC + I_0))
on the Contextual-DAG Register VM.

Coding (MUL6P6, all compound codes >= 6, atoms < 6):
  0, 3, 4, 5 -> True  (0 is ax0)
  1, 2       -> False (1 is halt target, cF = 2 is falsum)
  cI(a, b) = 6 * cPair(b, a) + 6   : a -> b
  cQ(x, a) = 6 * cPair(x, a) + 7   : forall v_x. a
  cM(a, b) = 6 * cPair(b, a) + 8   : v_b notin v_a
  cE(a, b) = 6 * cPair(b, a) + 9   : v_a != v_b
  cJ(a, b) = 6 * cPair(b, a) + 10  : J(v_a, v_b)   [graph of j: j(v_a) = v_b]
  cP(a, k) = 6 * cPair(k, a) + 11  : PureFV(a, k)  [syntactic pure-in certificate: FV(a) <= {0..k}]
"""

from __future__ import annotations

import itertools
import math
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple, Union


# ---------------------------------------------------------------------------
# 1. Exact Integer Cantor Pairing & MUL6P6 Coding (for small concrete codes)
# ---------------------------------------------------------------------------

def tri(n: int) -> int:
    return n * (n + 1) // 2


def cPair(x: int, y: int) -> int:
    return tri(x + y) + y


def cUnpair(n: int) -> Tuple[int, int]:
    s = (math.isqrt(8 * n + 1) - 1) // 2
    while tri(s + 1) <= n:
        s += 1
    while tri(s) > n:
        s -= 1
    y = n - tri(s)
    x = s - y
    if not (cPair(x, y) == n):
        raise RuntimeError('cPair(x, y) == n')
    return (x, y)


def cFst(n: int) -> int:
    return cUnpair(n)[0]


def cSnd(n: int) -> int:
    return cUnpair(n)[1]


cF_INT = 2


def cI_int(a: int, b: int) -> int:
    return 6 * cPair(b, a) + 6


def cQ_int(x: int, a: int) -> int:
    return 6 * cPair(x, a) + 7


def cM_int(a: int, b: int) -> int:
    return 6 * cPair(b, a) + 8


def cE_int(a: int, b: int) -> int:
    return 6 * cPair(b, a) + 9


def cJ_int(a: int, b: int) -> int:
    return 6 * cPair(b, a) + 10


def cP_int(a: int, k: int) -> int:
    return 6 * cPair(k, a) + 11


# ---------------------------------------------------------------------------
# 2. Exact Bijective Symbolic Code Representation (handles arbitrary depth!)
# ---------------------------------------------------------------------------
# A symbolic code `SCode` is an exact, lossless representation of a natural number
# built by the bijective MUL6P6 constructors:
#   - `int` (nonnegative literal variable / atom / small code)
#   - `("I", a, b)` -> 6*cPair(b, a) + 6   (a -> b)
#   - `("Q", x, a)` -> 6*cPair(x, a) + 7   (forall v_x. a)
#   - `("M", a, b)` -> 6*cPair(b, a) + 8   (v_b notin v_a)
#   - `("E", a, b)` -> 6*cPair(b, a) + 9   (v_a != v_b)
#   - `("J", a, b)` -> 6*cPair(b, a) + 10  (J(v_a, v_b))
#   - `("P", a, k)` -> 6*cPair(k, a) + 11  (PureFV(a, k))
#   - `("SUCC", x)` -> x + 1 (used ONLY if inc1 is applied to a non-tag, e.g. var+1)
# Notice the exact stack-bytecode laws matching MUL6P6 arithmetic:
#   ("I", top, t) + 1 == ("Q", t, top)
#   ("Q", t, top) + 1 == ("M", top, t)
#   ("M", top, t) + 1 == ("E", top, t)
#   ("E", top, t) + 1 == ("J", top, t)
#   ("J", top, t) + 1 == ("P", top, t)

SCode = Union[int, Tuple]


def sc_inc1(c: SCode) -> SCode:
    """Exact +1 operation on MUL6P6 codes."""
    if isinstance(c, int):
        return c + 1
    tag = c[0]
    if tag == "I":
        return ("Q", c[2], c[1])  # cI(top, t) + 1 = cQ(t, top)
    if tag == "Q":
        return ("M", c[2], c[1])  # cQ(t, top) + 1 = cM(top, t)
    if tag == "M":
        return ("E", c[1], c[2])  # cM(top, t) + 1 = cE(top, t)
    if tag == "E":
        return ("J", c[1], c[2])  # cE(top, t) + 1 = cJ(top, t)
    if tag == "J":
        return ("P", c[1], c[2])  # cJ(top, t) + 1 = cP(top, t)
    return ("SUCC", c)


def sc_to_int(c: SCode) -> int:
    """Convert small SCode to literal Python int (only for small depths!)."""
    if isinstance(c, int):
        return c
    tag = c[0]
    if tag == "I":
        return cI_int(sc_to_int(c[1]), sc_to_int(c[2]))
    if tag == "Q":
        return cQ_int(sc_to_int(c[1]), sc_to_int(c[2]))
    if tag == "M":
        return cM_int(sc_to_int(c[1]), sc_to_int(c[2]))
    if tag == "E":
        return cE_int(sc_to_int(c[1]), sc_to_int(c[2]))
    if tag == "J":
        return cJ_int(sc_to_int(c[1]), sc_to_int(c[2]))
    if tag == "P":
        return cP_int(sc_to_int(c[1]), sc_to_int(c[2]))
    if tag == "SUCC":
        return sc_to_int(c[1]) + 1
    raise ValueError(c)


def int_to_sc(n: int) -> SCode:
    if n < 6:
        return n
    q, tag = divmod(n - 6, 6)
    b, a = cUnpair(q)
    if tag == 0:
        return ("I", int_to_sc(a), int_to_sc(b))
    if tag == 1:
        return ("Q", b, int_to_sc(a))
    if tag == 2:
        return ("M", a, b)
    if tag == 3:
        return ("E", a, b)
    if tag == 4:
        return ("J", a, b)
    if tag == 5:
        return ("P", int_to_sc(a), b)
    raise AssertionError("unreachable")


# Constructors returning canonical SCode
cF: SCode = 2


def cI(a: SCode, b: SCode) -> SCode:
    return ("I", a, b)


def cQ(x: SCode, a: SCode) -> SCode:
    return ("Q", x, a)


def cM(a: SCode, b: SCode) -> SCode:
    return ("M", a, b)


def cE(a: SCode, b: SCode) -> SCode:
    return ("E", a, b)


def cJ(a: SCode, b: SCode) -> SCode:
    return ("J", a, b)


def cP(a: SCode, k: SCode) -> SCode:
    return ("P", a, k)


def cNeg(a: SCode) -> SCode:
    return cI(a, cF)


def cBundleNeg(items: Sequence[SCode], tail: SCode) -> SCode:
    acc = tail
    for x in reversed(items):
        acc = cI(x, acc)
    return cI(acc, cF)


def cBundleAll(items: Sequence[SCode]) -> SCode:
    if not (len(items) >= 1):
        raise RuntimeError('len(items) >= 1')
    if len(items) == 1:
        return items[0]
    return cBundleNeg(items[:-1], cNeg(items[-1]))


# ---------------------------------------------------------------------------
# 3. Exact PureFV Syntactic Predicate & AST Decoder / Finite-Model Evaluator
# ---------------------------------------------------------------------------

def _var_id(x: SCode) -> int:
    """Every variable slot in a formula is a natural number (represented as int or small SCode)."""
    if isinstance(x, int):
        return x
    # For symbolic SCode used as a fresh variable name (like `a` in cPElem(a) or cCoreQ(a,d,h)),
    # give it a canonical hashable tag distinct from any smaller variable!
    return x  # type: ignore[return-value]


def pure_fv_sc(c: SCode, k: SCode) -> bool:
    """Exact syntactic PureFV(c, k) on SCode (when k is an int)."""
    if not isinstance(k, int):
        return False
    return _pure_fv_set(c, frozenset(range(k + 1)))


def _pure_fv_set(c: SCode, allowed: frozenset) -> bool:
    if isinstance(c, int):
        if c < 6:
            return c == 2
        return _pure_fv_set(int_to_sc(c), allowed)
    tag = c[0]
    if tag == "I":
        return _pure_fv_set(c[1], allowed) and _pure_fv_set(c[2], allowed)
    if tag == "Q":
        return isinstance(c[1], int) and _pure_fv_set(c[2], allowed | {c[1]})
    if tag == "M":
        return isinstance(c[1], int) and isinstance(c[2], int) and (c[1] in allowed) and (c[2] in allowed)
    return False


def decode_ast(c: SCode):
    """Decode any SCode into a structured FOL AST tuple."""
    if isinstance(c, int):
        if c < 6:
            return ("BOT",) if c in (1, 2) else ("TOP",)
        return decode_ast(int_to_sc(c))
    tag = c[0]
    if tag == "I":
        return ("IMP", decode_ast(c[1]), decode_ast(c[2]))
    if tag == "Q":
        return ("ALL", c[1], decode_ast(c[2]))
    if tag == "M":
        return ("NMEM", c[2], c[1])  # v_{c[2]} notin v_{c[1]}
    if tag == "E":
        return ("NEQ", c[1], c[2])   # v_{c[1]} != v_{c[2]}
    if tag == "J":
        return ("J", c[1], c[2])     # J(v_{c[1]}, v_{c[2]})
    if tag == "P":
        return ("PURE", c[1], c[2])  # PureFV(c[1], c[2])
    raise ValueError(f"Cannot decode SCode: {c!r}")


def _vname(v) -> str:
    return f"v{v}" if isinstance(v, int) else f"v[{pretty_ast(decode_ast(v))}]"


def pretty_ast(ast) -> str:
    op = ast[0]
    if op == "BOT":
        return "⊥"
    if op == "TOP":
        return "⊤"
    if op == "NMEM":
        return f"({_vname(ast[1])} ∉ {_vname(ast[2])})"
    if op == "NEQ":
        return f"({_vname(ast[1])} ≠ {_vname(ast[2])})"
    if op == "J":
        return f"J({_vname(ast[1])}, {_vname(ast[2])})"
    if op == "PURE":
        return f"PureFV({pretty_ast(decode_ast(ast[1]))}, k={ast[2]})"
    if op == "ALL":
        return f"(∀{_vname(ast[1])}. {pretty_ast(ast[2])})"
    if op == "IMP":
        if ast[2] == ("BOT",):
            return f"¬{pretty_ast(ast[1])}"
        return f"({pretty_ast(ast[1])} → {pretty_ast(ast[2])})"
    raise ValueError(ast)


def ast_free_vars(ast) -> Set:
    op = ast[0]
    if op in ("BOT", "TOP", "PURE"):
        return set()
    if op in ("NMEM", "NEQ", "J"):
        return {ast[1], ast[2]}
    if op == "ALL":
        return ast_free_vars(ast[2]) - {ast[1]}
    if op == "IMP":
        return ast_free_vars(ast[1]) | ast_free_vars(ast[2])
    raise ValueError(ast)


def ast_size(ast) -> int:
    op = ast[0]
    if op in ("BOT", "TOP", "NMEM", "NEQ", "J", "PURE"):
        return 1
    if op == "ALL":
        return 1 + ast_size(ast[2])
    if op == "IMP":
        return 1 + ast_size(ast[1]) + ast_size(ast[2])
    raise ValueError(ast)


def eval_ast(ast, domain: Sequence, mem_rel: Callable, j_rel: Callable, env: Dict) -> bool:
    op = ast[0]
    if op == "BOT":
        return False
    if op == "TOP":
        return True
    if op == "NMEM":
        return not mem_rel(env[ast[1]], env[ast[2]])
    if op == "NEQ":
        return env[ast[1]] != env[ast[2]]
    if op == "J":
        return bool(j_rel(env[ast[1]], env[ast[2]]))
    if op == "PURE":
        return pure_fv_sc(ast[1], ast[2])
    if op == "IMP":
        return (not eval_ast(ast[1], domain, mem_rel, j_rel, env)) or eval_ast(ast[2], domain, mem_rel, j_rel, env)
    if op == "ALL":
        var, body = ast[1], ast[2]
        old = env.get(var, None)
        had = var in env
        for x in domain:
            env[var] = x
            if not eval_ast(body, domain, mem_rel, j_rel, env):
                if had:
                    env[var] = old
                else:
                    del env[var]
                return False
        if had:
            env[var] = old
        else:
            del env[var]
        return True
    raise ValueError(ast)


# ---------------------------------------------------------------------------
# 4. Exact Axiom Definitions (Reference Formulas)
# ---------------------------------------------------------------------------

def cAxA16(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cQ(h, cI(cI(cQ(h, a), cF), d)), cI(cI(cQ(h, d), cF), a))


def cAxA5p(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cQ(d, cQ(a, h)), cQ(a, cQ(d, h)))


def cAxA2(d: SCode, h: SCode) -> SCode:
    return cI(cQ(h, cE(d, h)), cF)


def cAxA7(a: SCode, d: SCode, h: SCode, u: SCode) -> SCode:
    return cI(cI(cI(a, u), d), cI(cI(d, a), cI(h, a)))


# --- Ungated Pure-{in} Elementarity Engine (cAxU) ---

def cPBot(a: SCode) -> SCode:
    return cP(cF, a)


def cPDiag(d: SCode) -> SCode:
    return cP(cM(d, d), d)


def cPDecL(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cP(cM(sc_inc1(a), d), h), cP(cM(a, d), h))


def cPSym(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cP(cM(d, h), a), cP(cM(h, d), a))


def cPImp(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cP(d, a), cI(cP(h, a), cP(cI(d, h), a)))


def cPAll(a: SCode, d: SCode) -> SCode:
    ap1 = sc_inc1(a)
    return cI(cP(d, ap1), cP(cQ(ap1, d), a))


def cPElem(a: SCode) -> SCode:
    return cI(
        cP(a, 0),
        cI(
            cQ(0, cI(cI(a, cF), cE(0, a))),
            cQ(0, cI(cJ(a, 0), a)),
        ),
    )


def cAxU(a: SCode, d: SCode, h: SCode) -> SCode:
    return cBundleAll([
        cPBot(a),
        cPDiag(d),
        cPDecL(a, d, h),
        cPSym(a, d, h),
        cPImp(a, d, h),
        cPAll(a, d),
        cPElem(a),
    ])


# --- Gated Set-Theory + J + DC_chain + G_B2(J) Bundle (cAxG_RDC, guarded by a != d and a != h) ---

def cVMQ(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cM(d, h), cQ(a, cM(d, h)))


def cVMJ(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cJ(d, h), cQ(a, cJ(d, h)))


def cA34Q(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cI(cQ(a, cI(cM(a, h), cM(a, d))), cI(cQ(a, cI(cM(h, a), cM(d, a))), cF)), cE(d, h))


def cA34J(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cI(cQ(a, cI(cJ(d, a), cJ(h, a))), cI(cQ(a, cI(cJ(a, d), cJ(a, h))), cF)), cE(d, h))


def cSubQ(a: SCode, d: SCode, h: SCode) -> SCode:
    return cQ(a, cI(cM(h, a), cM(d, a)))


def cExt(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cSubQ(a, d, h), cI(cSubQ(a, h, d), cI(cE(d, h), cF)))


def cFound(a: SCode, d: SCode, h: SCode) -> SCode:
    disj_hd = cQ(a, cI(cI(cM(h, a), cF), cM(d, a)))
    return cI(cQ(h, cI(disj_hd, cM(d, h))), cQ(h, cM(d, h)))


def cJTot(a: SCode, d: SCode) -> SCode:
    return cI(cQ(a, cI(cJ(d, a), cF)), cF)


def cJFun(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cJ(a, d), cI(cJ(a, h), cI(cE(d, h), cF)))


def cJInj(a: SCode, d: SCode, h: SCode) -> SCode:
    return cI(cJ(d, a), cI(cJ(h, a), cI(cE(d, h), cF)))


def cJMem() -> SCode:
    return cI(cJ(0, 2), cI(cJ(1, 3), cI(cM(2, 3), cM(0, 1))))


def cJNontriv() -> SCode:
    return cI(cQ(0, cQ(1, cI(cJ(0, 1), cI(cE(0, 1), cF)))), cF)


def cDCChain() -> SCode:
    sub_CT = cSubQ(4, 1, 0)
    sub_XY = cSubQ(4, 2, 3)
    sub_YX = cSubQ(4, 3, 2)
    chain_C = cQ(2, cQ(3, cI(cI(sub_YX, cF), cI(cI(sub_XY, cF), cI(cI(cM(1, 3), cF), cM(1, 2))))))
    nomax_C = cQ(2, cI(cQ(3, cI(cI(sub_YX, cF), cM(1, 3))), cM(1, 2)))
    empty_C = cQ(2, cM(1, 2))
    ant = cQ(1, cI(sub_CT, cI(chain_C, cI(nomax_C, empty_C))))
    nostrictmax_T = cQ(2, cI(cQ(3, cI(cI(cI(sub_XY, sub_YX), cF), cM(0, 3))), cM(0, 2)))
    empty_T = cQ(2, cM(0, 2))
    return cI(ant, cI(nostrictmax_T, empty_T))


def cHB(a: SCode, h: SCode) -> SCode:
    return cQ(h, cI(a, cI(cQ(h, cI(a, cM(a, h))), cF)))


def cHS(a: SCode, d: SCode, h: SCode) -> SCode:
    return cQ(d, cI(a, cI(cQ(d, cI(cSubQ(a, d, h), cHB(a, h))), cF)))


def cHP(a: SCode, d: SCode, h: SCode) -> SCode:
    return cQ(h, cI(cHS(a, d, h), cM(a, h)))


def cCoreQ(a: SCode, d: SCode, h: SCode) -> SCode:
    return cQ(a, cI(cHB(a, h), cI(cHP(a, d, h), cF)))


def cAxG_RDC(a: SCode, d: SCode, h: SCode) -> SCode:
    return cBundleNeg(
        [
            cVMQ(a, d, h),
            cVMJ(a, d, h),
            cA34Q(a, d, h),
            cA34J(a, d, h),
            cExt(a, d, h),
            cFound(a, d, h),
            cJTot(a, d),
            cJFun(a, d, h),
            cJInj(a, d, h),
            cJMem(),
            cJNontriv(),
            cDCChain(),
        ],
        cCoreQ(a, d, h),
    )


# ---------------------------------------------------------------------------
# 5. Stack Bytecode Compiler (Exact ZF171 10-Atom Bytecode Language!)
# ---------------------------------------------------------------------------

class StackEmit:
    def __init__(self) -> None:
        self.toks: List[str] = []

    def raw(self, *ts: str) -> None:
        self.toks.extend(ts)

    def push_const(self, n: int) -> None:
        self.toks.append("p0")
        for _ in range(n):
            self.toks.append("inc1")

    def push_a(self) -> None:
        self.toks.append("pa")

    def push_a_plus_1(self) -> None:
        self.toks.extend(["pa", "inc1"])

    def push_d(self) -> None:
        self.toks.append("pd")

    def push_h(self) -> None:
        self.toks.append("ph")

    def op_I(self) -> None:
        self.toks.append("opI")

    def op_Q(self) -> None:
        self.toks.extend(["opI", "inc1"])

    def op_M(self) -> None:
        self.toks.extend(["opI", "inc1", "inc1"])

    def op_E(self) -> None:
        self.toks.extend(["opI", "inc1", "inc1", "inc1"])

    def op_J(self) -> None:
        self.toks.extend(["opI", "inc1", "inc1", "inc1", "inc1"])

    def op_P(self) -> None:
        self.toks.extend(["opI", "inc1", "inc1", "inc1", "inc1", "inc1"])

    def neg(self) -> None:
        self.push_const(cF_INT)
        self.op_I()

    def push_var(self, v) -> None:
        if isinstance(v, int):
            self.push_const(v)
        elif v == "a":
            self.push_a()
        elif v == "a+1":
            self.push_a_plus_1()
        elif v == "d":
            self.push_d()
        elif v == "h":
            self.push_h()
        else:
            raise ValueError(f"Unknown var spec: {v!r}")

    def emit_M(self, x, y) -> None:
        self.push_var(x); self.push_var(y); self.op_M()

    def emit_E(self, x, y) -> None:
        self.push_var(x); self.push_var(y); self.op_E()

    def emit_J(self, x, y) -> None:
        self.push_var(x); self.push_var(y); self.op_J()

    def emit_SubQ(self, bv, x, y) -> None:
        self.emit_M(y, bv)
        self.emit_M(x, bv)
        self.op_I()
        self.push_var(bv)
        self.op_Q()

    def emit_HB(self) -> None:
        self.push_a()
        self.push_a()
        self.emit_M("a", "h")
        self.op_I()
        self.push_h(); self.op_Q()
        self.neg()
        self.op_I()
        self.push_h(); self.op_Q()


def _emit_dc_chain(e: StackEmit) -> None:
    e.emit_SubQ(4, 1, 0)
    e.emit_SubQ(4, 3, 2); e.neg()
    e.emit_SubQ(4, 2, 3); e.neg()
    e.emit_M(1, 3); e.neg()
    e.emit_M(1, 2)
    e.op_I(); e.op_I(); e.op_I()
    e.push_const(3); e.op_Q(); e.push_const(2); e.op_Q()
    e.emit_SubQ(4, 3, 2); e.neg(); e.emit_M(1, 3); e.op_I(); e.push_const(3); e.op_Q()
    e.emit_M(1, 2); e.op_I(); e.push_const(2); e.op_Q()
    e.emit_M(1, 2); e.push_const(2); e.op_Q()
    e.op_I(); e.op_I(); e.op_I(); e.push_const(1); e.op_Q()
    e.emit_SubQ(4, 2, 3); e.emit_SubQ(4, 3, 2); e.op_I(); e.neg()
    e.emit_M(0, 3); e.op_I(); e.push_const(3); e.op_Q()
    e.emit_M(0, 2); e.op_I(); e.push_const(2); e.op_Q()
    e.emit_M(0, 2); e.push_const(2); e.op_Q()
    e.op_I(); e.op_I()


def build_ax_bytecode_rdc(
    extra_unsound_axiom: Optional[str] = None,
) -> List[str]:
    """Emit complete straight-line stack bytecode `axTokensBody ++ ['gate']` for
    ZF(j) + DC + Reinhardt (or a positive-halt smoke-test variant).
    """
    e = StackEmit()

    # Block 1: cQ u h, unpH, cAxA7(a, d2, h2, u)
    e.raw("ph", "pd", "opI", "inc1")
    e.raw("unpH")
    e.raw("pa", "pd", "opI")
    e.raw("a7Head")
    e.raw("pd", "pa", "opI")
    e.raw("ph", "pa", "opI")
    e.raw("opI", "opI")

    # Block 2: cAxA2(d2, h2)
    e.emit_E("d", "h"); e.push_h(); e.op_Q(); e.neg()

    # Block 3: cAxA5'(a, d2, h2)
    e.push_h(); e.push_a(); e.op_Q(); e.push_d(); e.op_Q()
    e.push_h(); e.push_d(); e.op_Q(); e.push_a(); e.op_Q()
    e.op_I()

    # Block 4: cAxA16(a, d2, h2)
    e.push_a(); e.push_h(); e.op_Q(); e.neg(); e.push_d(); e.op_I(); e.push_h(); e.op_Q()
    e.push_d(); e.push_h(); e.op_Q(); e.neg(); e.push_a(); e.op_I()
    e.op_I()

    # Block 5: cAxU(a, d2, h2) (ungated Pure-{in} elementarity engine)
    u_count = 0
    e.push_const(cF_INT); e.push_a(); e.op_P(); u_count += 1
    e.emit_M("d", "d"); e.push_d(); e.op_P(); u_count += 1
    e.emit_M("a+1", "d"); e.push_h(); e.op_P()
    e.emit_M("a", "d"); e.push_h(); e.op_P()
    e.op_I(); u_count += 1
    e.emit_M("d", "h"); e.push_a(); e.op_P()
    e.emit_M("h", "d"); e.push_a(); e.op_P()
    e.op_I(); u_count += 1
    e.push_d(); e.push_a(); e.op_P()
    e.push_h(); e.push_a(); e.op_P()
    e.push_d(); e.push_h(); e.op_I(); e.push_a(); e.op_P()
    e.op_I(); e.op_I(); u_count += 1
    e.push_d(); e.push_a_plus_1(); e.op_P()
    e.push_d(); e.push_a_plus_1(); e.op_Q(); e.push_a(); e.op_P()
    e.op_I(); u_count += 1
    e.push_a(); e.push_const(0); e.op_P()
    e.push_a(); e.neg(); e.emit_E(0, "a"); e.op_I(); e.push_const(0); e.op_Q()
    e.emit_J("a", 0); e.push_a(); e.op_I(); e.push_const(0); e.op_Q()
    e.op_I(); e.op_I(); u_count += 1

    if extra_unsound_axiom == "bot":
        e.push_const(cF_INT); u_count += 1
    elif extra_unsound_axiom == "id_j":
        e.emit_J(0, 1); e.emit_E(0, 1); e.neg(); e.op_I()
        e.push_const(1); e.op_Q(); e.push_const(0); e.op_Q()
        u_count += 1
    elif extra_unsound_axiom == "not_dc":
        _emit_dc_chain(e)
        e.neg()
        u_count += 1
    elif extra_unsound_axiom is not None:
        raise ValueError(f"Unknown extra_unsound_axiom: {extra_unsound_axiom!r}")

    e.neg()
    for _ in range(u_count - 1):
        e.op_I()
    e.neg()

    # Block 6: cAxG_RDC(a, d2, h2) (gated by a != d2 and a != h2)
    g_count = 0
    # G1: cVMQ
    e.emit_M("d", "h"); e.emit_M("d", "h"); e.push_a(); e.op_Q(); e.op_I(); g_count += 1
    # G2: cVMJ
    e.emit_J("d", "h"); e.emit_J("d", "h"); e.push_a(); e.op_Q(); e.op_I(); g_count += 1
    # G3: cA34Q
    e.emit_M("a", "h"); e.emit_M("a", "d"); e.op_I(); e.push_a(); e.op_Q()
    e.emit_M("h", "a"); e.emit_M("d", "a"); e.op_I(); e.push_a(); e.op_Q(); e.neg()
    e.op_I(); e.emit_E("d", "h"); e.op_I(); g_count += 1
    # G4: cA34J
    e.emit_J("d", "a"); e.emit_J("h", "a"); e.op_I(); e.push_a(); e.op_Q()
    e.emit_J("a", "d"); e.emit_J("a", "h"); e.op_I(); e.push_a(); e.op_Q(); e.neg()
    e.op_I(); e.emit_E("d", "h"); e.op_I(); g_count += 1
    # G5: cExt
    e.emit_SubQ("a", "d", "h")
    e.emit_SubQ("a", "h", "d")
    e.emit_E("d", "h"); e.neg()
    e.op_I(); e.op_I(); g_count += 1
    # G6: cFound
    e.emit_M("h", "a"); e.neg(); e.emit_M("d", "a"); e.op_I(); e.push_a(); e.op_Q()
    e.emit_M("d", "h"); e.op_I(); e.push_h(); e.op_Q()
    e.emit_M("d", "h"); e.push_h(); e.op_Q()
    e.op_I(); g_count += 1
    # G7: cJTot
    e.emit_J("d", "a"); e.neg(); e.push_a(); e.op_Q(); e.neg(); g_count += 1
    # G8: cJFun
    e.emit_J("a", "d"); e.emit_J("a", "h"); e.emit_E("d", "h"); e.neg(); e.op_I(); e.op_I(); g_count += 1
    # G9: cJInj
    e.emit_J("d", "a"); e.emit_J("h", "a"); e.emit_E("d", "h"); e.neg(); e.op_I(); e.op_I(); g_count += 1
    # G10: cJMem
    e.emit_J(0, 2); e.emit_J(1, 3); e.emit_M(2, 3); e.emit_M(0, 1); e.op_I(); e.op_I(); e.op_I(); g_count += 1
    # G11: cJNontriv
    e.emit_J(0, 1); e.emit_E(0, 1); e.neg(); e.op_I(); e.push_const(1); e.op_Q(); e.push_const(0); e.op_Q(); e.neg()
    g_count += 1
    # G12: cDCChain
    _emit_dc_chain(e); g_count += 1

    # CoreQ
    e.emit_HB()
    e.push_a()
    e.emit_SubQ("a", "d", "h")
    e.emit_HB()
    e.op_I(); e.push_d(); e.op_Q(); e.neg(); e.op_I(); e.push_d(); e.op_Q()
    e.emit_M("a", "h"); e.op_I(); e.push_h(); e.op_Q()
    e.neg(); e.op_I(); e.push_a(); e.op_Q()

    for _ in range(g_count):
        e.op_I()
    e.neg()
    e.raw("aToT", "gate")
    return e.toks


# ---------------------------------------------------------------------------
# 6. Symbolic Bytecode Executor (exact match to AxSymNat in Simulation.lean!)
# ---------------------------------------------------------------------------

def exec_ax_bytecode_sym(toks: Sequence[str], t: SCode, stk: List[SCode], a: int, d: int, h: int, pl: int):
    stk = list(stk)
    s1 = s2 = 0
    for tok in toks:
        if tok == "inc1":
            t = sc_inc1(t)
        elif tok == "p0":
            stk.append(t); t = 0
        elif tok == "ph":
            stk.append(t); t = h
        elif tok == "pd":
            stk.append(t); t = d
        elif tok == "pa":
            stk.append(t); t = a
        elif tok == "opI":
            top = stk.pop()
            t = cI(top, t)
        elif tok == "unpH":
            x, pl = cUnpair(pl)
            h += x
        elif tok == "a7Head":
            x, pl = cUnpair(pl)
            d += x
            t = cI(t, d)
        elif tok == "aToT":
            s1 = a; s2 = a; a = 0
        elif tok == "gate":
            if s1 == h:
                t = 0
            brk = (s1 != d)
            d = h = s1 = s2 = 0
            return (brk, t, stk, pl)
        else:
            raise ValueError(f"Unknown token: {tok!r}")
    raise AssertionError("Missing gate token")


# ---------------------------------------------------------------------------
# 7. Exhaustive Self-Tests (Symbolic + Concrete Int + Finite Models)
# ---------------------------------------------------------------------------

def run_self_tests() -> None:
    toks = build_ax_bytecode_rdc()
    print(f"ax_bytecode_rdc length: {len(toks)} tokens")

    # 1. Verify exact bit-for-bit algebraic tag increment identities on concrete ints!
    for x in range(5):
        for y in range(5):
            if not (cI_int(x, y) + 1 == cQ_int(y, x)):
                raise RuntimeError('cI_int(x, y) + 1 == cQ_int(y, x)')
            if not (cQ_int(y, x) + 1 == cM_int(x, y)):
                raise RuntimeError('cQ_int(y, x) + 1 == cM_int(x, y)')
            if not (cM_int(x, y) + 1 == cE_int(x, y)):
                raise RuntimeError('cM_int(x, y) + 1 == cE_int(x, y)')
            if not (cE_int(x, y) + 1 == cJ_int(x, y)):
                raise RuntimeError('cE_int(x, y) + 1 == cJ_int(x, y)')
            if not (cJ_int(x, y) + 1 == cP_int(x, y)):
                raise RuntimeError('cJ_int(x, y) + 1 == cP_int(x, y)')
            if not (int_to_sc(cI_int(x, y)) == ("I", x, y)):
                raise RuntimeError('int_to_sc(cI_int(x, y)) == ("I", x, y)')
            if not (int_to_sc(cQ_int(y, x)) == ("Q", y, x)):
                raise RuntimeError('int_to_sc(cQ_int(y, x)) == ("Q", y, x)')
            if not (int_to_sc(cM_int(x, y)) == ("M", x, y)):
                raise RuntimeError('int_to_sc(cM_int(x, y)) == ("M", x, y)')
            if not (int_to_sc(cE_int(x, y)) == ("E", x, y)):
                raise RuntimeError('int_to_sc(cE_int(x, y)) == ("E", x, y)')
            if not (int_to_sc(cJ_int(x, y)) == ("J", x, y)):
                raise RuntimeError('int_to_sc(cJ_int(x, y)) == ("J", x, y)')
            if not (int_to_sc(cP_int(x, y)) == ("P", x, y)):
                raise RuntimeError('int_to_sc(cP_int(x, y)) == ("P", x, y)')
            # Check strict freshVar < code bound
            for code in (cI_int(x, y), cQ_int(y, x), cM_int(x, y), cE_int(x, y), cJ_int(x, y), cP_int(x, y)):
                if not (code >= 6 and code > max(x, y) + 1):
                    raise RuntimeError('code >= 6 and code > max(x, y) + 1')
    print("[PASS] Exact MUL6P6 integer coding & +1 tag-stepping identities verified!")

    # 2. Verify symbolic bytecode execution matches reference formulas bit-for-bit!
    for a, u, x, h0, y in [(0, 1, 0, 2, 0), (5, 2, 3, 1, 4), (3, 1, 2, 0, 3), (4, 0, 0, 4, 0)]:
        d2 = u + x
        h2 = h0 + y
        pl0 = cPair(y, cPair(x, 77))
        brk, t_out, stk_out, pl_out = exec_ax_bytecode_sym(toks, 999, [], a, u, h0, pl0)
        if not (pl_out == 77):
            raise RuntimeError('pl_out == 77')
        if not (brk == (a != d2)):
            raise RuntimeError('brk == (a != d2)')
        expected_stk = [
            999,
            cQ(u, h0),
            cAxA7(a, d2, h2, u),
            cAxA2(d2, h2),
            cAxA5p(a, d2, h2),
            cAxA16(a, d2, h2),
            cAxU(a, d2, h2),
        ]
        if not (stk_out == expected_stk):
            raise RuntimeError(f"Stack mismatch for {(a,u,x,h0,y)}")
        expected_t = 0 if a == h2 else cAxG_RDC(a, d2, h2)
        if not (t_out == expected_t):
            raise RuntimeError(f"t mismatch for {(a,u,x,h0,y)}")
    print("[PASS] Symbolic bytecode execution matches cAxA7..cAxU..cAxG_RDC identically!")

    # 3. Verify DC_chain AST properties!
    dc_code = cDCChain()
    dc_ast = decode_ast(dc_code)
    if not (ast_free_vars(dc_ast) == {0}):
        raise RuntimeError(f"Wrong DC_chain FV: {ast_free_vars(dc_ast)}")
    if not (pure_fv_sc(dc_code, 0)):
        raise RuntimeError("DC_chain must satisfy PureFV(_, 0)!")
    print(f"[PASS] DC_chain: AST nodes={ast_size(dc_ast)}, FV={ast_free_vars(dc_ast)}, PureFV(0)=True")

    # 4. Finite-model verification on V_3 and V_4 + adversarial countermodels!
    e0 = frozenset()
    e1 = frozenset({e0})
    e2 = frozenset({e1})
    e3 = frozenset({e0, e1})
    V3 = [e0, e1, e2, e3]
    mem_std = lambda x, y: x in y
    j_id = lambda x, y: x == y
    j_const = lambda x, y: y == e1

    def check_valid(name: str, code: SCode, dom, mem_r, j_r, expect: bool = True) -> None:
        ast = decode_ast(code)
        fvs = sorted(ast_free_vars(ast), key=str)
        all_true = True
        for vals in itertools.product(dom, repeat=len(fvs)):
            env = dict(zip(fvs, vals))
            if not eval_ast(ast, dom, mem_r, j_r, env):
                all_true = False
                break
        if not (all_true == expect):
            raise RuntimeError(f"Axiom {name} validity={all_true}, expected={expect}!\n  AST: {pretty_ast(ast)}")

    # Test ALL ungated axioms U1..U7 on (V3, ∈, id) including variable collisions and small pure formulas!
    is_empty = cQ(1, cM(0, 1))  # ∀v1. v1 ∉ v0  (i.e. v0 = ∅)
    is_empty_int = sc_to_int(is_empty)
    if not (pure_fv_sc(is_empty_int, 0)):
        raise RuntimeError('pure_fv_sc(is_empty_int, 0)')
    # Also a non-pure formula `J(0, 0)` and a 2-free-var formula `v1 ∉ v0`!
    j_self_int = sc_to_int(cJ(0, 0))
    mem01_int = sc_to_int(cM(0, 1))
    if not (not pure_fv_sc(j_self_int, 0)):
        raise RuntimeError('not pure_fv_sc(j_self_int, 0)')
    if not (not pure_fv_sc(mem01_int, 0)):
        raise RuntimeError('not pure_fv_sc(mem01_int, 0)')

    for a, d, h in [
        (0, 0, 0), (0, 1, 2), (2, 2, 1), (1, 0, 1),
        (is_empty_int, 0, 1), (j_self_int, 1, 2), (mem01_int, 0, 2),
    ]:
        check_valid(f"cAxU({a},{d},{h})", cAxU(a, d, h), V3, mem_std, j_id, True)

    check_valid("cPElem(is_empty) on id", cPElem(is_empty_int), V3, mem_std, j_id, True)
    check_valid("cPElem(is_empty) on non-elem const j (MUST BE FALSE)", cPElem(is_empty_int), V3, mem_std, j_const, False)
    check_valid("cPElem(j_self) vacuously TRUE on non-elem j", cPElem(j_self_int), V3, mem_std, j_const, True)
    check_valid("cPElem(mem01) vacuously TRUE on non-elem j", cPElem(mem01_int), V3, mem_std, j_const, True)

    # Test gated axioms G1..G12 (individually) on (V3, ∈, id)
    for a, d, h in [(0, 1, 2), (0, 1, 1), (2, 0, 1)]:
        if not (a != d and a != h):
            raise RuntimeError('a != d and a != h')
        check_valid(f"cVMQ({a},{d},{h})", cVMQ(a, d, h), V3, mem_std, j_id, True)
        check_valid(f"cVMJ({a},{d},{h})", cVMJ(a, d, h), V3, mem_std, j_id, True)
        check_valid(f"cA34Q({a},{d},{h})", cA34Q(a, d, h), V3, mem_std, j_id, True)
        check_valid(f"cA34J({a},{d},{h})", cA34J(a, d, h), V3, mem_std, j_id, True)
        check_valid(f"cExt({a},{d},{h})", cExt(a, d, h), V3, mem_std, j_id, True)
        check_valid(f"cFound({a},{d},{h})", cFound(a, d, h), V3, mem_std, j_id, True)
        check_valid(f"cJTot({a},{d})", cJTot(a, d), V3, mem_std, j_id, True)
        check_valid(f"cJFun({a},{d},{h})", cJFun(a, d, h), V3, mem_std, j_id, True)
        check_valid(f"cJInj({a},{d},{h})", cJInj(a, d, h), V3, mem_std, j_id, True)

    check_valid("cJMem on id", cJMem(), V3, mem_std, j_id, True)
    check_valid("cJNontriv on id (MUST BE FALSE)", cJNontriv(), V3, mem_std, j_id, False)
    check_valid("cJNontriv on swap (MUST BE TRUE)", cJNontriv(), V3, mem_std, lambda x, y: (y == e1 if x == e0 else (y == e0 if x == e1 else y == x)), True)
    check_valid("cDCChain on V3", cDCChain(), V3, mem_std, j_id, True)

    # Adversarial countermodels
    check_valid("cFound on Quine atom (MUST BE FALSE)", cFound(0, 1, 2), [0, 1], lambda x, y: x == 1 and y == 1, j_id, False)
    check_valid("cExt on 2 empty sets (MUST BE FALSE)", cExt(0, 1, 2), [0, 1], lambda x, y: False, j_id, False)
    check_valid("cJFun on multivalued J (MUST BE FALSE)", cJFun(0, 1, 2), [0, 1], mem_std, lambda x, y: True, False)
    check_valid("cJInj on const J (MUST BE FALSE)", cJInj(0, 1, 2), V3, mem_std, j_const, False)
    check_valid("cJTot on empty J (MUST BE FALSE)", cJTot(0, 1), V3, mem_std, lambda x, y: False, False)
    check_valid("cJMem on non-monotone swap (MUST BE FALSE)", cJMem(), V3, mem_std, lambda x, y: (y == e1 if x == e0 else (y == e0 if x == e1 else y == x)), False)

    # Verify DC_chain on all 16/16 sets T in V_4!
    V4_list = [frozenset(V3[i] for i in range(4) if (mask >> i) & 1) for mask in range(16)]
    for T in V4_list:
        if not (eval_ast(dc_ast, V4_list, mem_std, j_id, {0: T})):
            raise RuntimeError(f"DC_chain failed on T={T}")
    print("[PASS] ALL finite-model soundness & adversarial countermodel tests PASSED (incl. 16/16 V_4 for DC_chain)!")

    # Print human-readable dump of all key axioms
    print("\n--- Decoded Axiom Summary (at a=0, d=1, h=2) ---")
    for label, code in [
        ("P-Bot(0)", cPBot(0)),
        ("P-Diag(1)", cPDiag(1)),
        ("P-DecL(0,1,2)", cPDecL(0, 1, 2)),
        ("P-Sym(0,1,2)", cPSym(0, 1, 2)),
        ("P-Imp(0,1,2)", cPImp(0, 1, 2)),
        ("P-All(0,1)", cPAll(0, 1)),
        ("P-Elem(is_empty)", cPElem(is_empty_int)),
        ("cVMQ(0,1,2)", cVMQ(0, 1, 2)),
        ("cVMJ(0,1,2)", cVMJ(0, 1, 2)),
        ("cA34Q(0,1,2)", cA34Q(0, 1, 2)),
        ("cA34J(0,1,2)", cA34J(0, 1, 2)),
        ("cExt(0,1,2)", cExt(0, 1, 2)),
        ("cFound(0,1,2)", cFound(0, 1, 2)),
        ("cJTot(0,1)", cJTot(0, 1)),
        ("cJFun(0,1,2)", cJFun(0, 1, 2)),
        ("cJInj(0,1,2)", cJInj(0, 1, 2)),
        ("cJMem", cJMem()),
        ("cJNontriv", cJNontriv()),
        ("cDCChain", cDCChain()),
    ]:
        print(f"  {label:18s}: {pretty_ast(decode_ast(code))}")


if __name__ == "__main__":
    run_self_tests()
