# maxilism | CC BY 4.0
"""Exact Specification & Reference Proof Enumerator for C_{0#} (Streamlined v6 4-Command Architecture).

8-tag Cantor-paired Gödel coding (all compound codes >= 8; atoms < 8: 0=top, 1=halt, 2=bot):
  cI(a, b)  = 8 * cPair(b, a) + 8    (a -> b)
  cQ(x, a)  = 8 * cPair(x, a) + 9    (forall v_x. a)
  cM(a, b)  = 8 * cPair(b, a) + 10   (v_b notin v_a)
  cE(a, b)  = 8 * cPair(b, a) + 11   (v_a != v_b)
  cJ(a, b)  = 8 * cPair(b, a) + 12   (J(v_a, v_b))
  cEJ(l, r) = 8 * cPair(r, l) + 13   (n-free meta-judgment ValidEJ(l, r))
  cET(k, f) = 8 * cPair(k, f) + 14   (meta-judgment: forall s' with /\\_{2i<k} J(s'(2i),s'(2i+1)), [[f]]_{s'})
  cEK(y, x) = 8 * cPair(x, y) + 15   (curried EImp bridge: y=cI(psi_L,phi_R), x=cI(phi_L,psi_L), ValidEJ(phi_L,phi_R))

Commands:
  tag == 0 : SHIFT (halt iff t + h == 1)
  tag == 1 : MP    (modus ponens)
  tag == 2 : EIMP2 (emits EImp2, EWrapJStep, EAll, and guarded EAtom [2a!=h2 & a!=d2], sharing 2-way guard tail)
  tag >= 3 : AX    (a = tag - 3; emits GEN, A7, A2, A5', A16, EImp1, and gated G0Sharp [a!=h2 & a!=d2])

Key mathematical eliminations (proved in PROOF.md, ZERO AC needed):
  - OrdM (Ord <= M) is a 6-line theorem of ZF(J) + MTrans + MCover + SepM!
  - MoveOrd (exists alpha in Ord. j(alpha) != alpha) is replaced by 18-token MoveRank (exists x in M. x in j(x))!
  - JFunc is a 3-line theorem of EExport + JRange + MTrans + Ext!
  - EExport + ESepM fused into single EExportSepM with double-negation cancellation & zero C1/C2 constants!
  - 2-way ZF171 guard (a != h2 and a != d2) is 100% sound for every axiom in G0Sharp AND factored outside D2!
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Optional, Tuple


def tri(n: int) -> int:
    return n * (n + 1) // 2


def cPair(x: int, y: int) -> int:
    return tri(x + y) + y


def cUnpair(n: int) -> Tuple[int, int]:
    s = (math.isqrt(8 * n + 1) - 1) // 2
    y = n - tri(s)
    x = s - y
    return (x, y)


def cFst(n: int) -> int:
    return cUnpair(n)[0]


def cSnd(n: int) -> int:
    return cUnpair(n)[1]


cF = 2


def cI(a: int, b: int) -> int:
    return 8 * cPair(b, a) + 8


def cQ(x: int, a: int) -> int:
    return 8 * cPair(x, a) + 9


def cM(a: int, b: int) -> int:
    return 8 * cPair(b, a) + 10


def cE(a: int, b: int) -> int:
    return 8 * cPair(b, a) + 11


def cJ(a: int, b: int) -> int:
    return 8 * cPair(b, a) + 12


def cEJ(phi_L: int, phi_R: int) -> int:
    return 8 * cPair(phi_R, phi_L) + 13


def cET(k: int, phi: int) -> int:
    return 8 * cPair(k, phi) + 14


def cEK(y: int, x: int) -> int:
    return 8 * cPair(x, y) + 15


def cNot(a: int) -> int:
    return cI(a, cF)


def pretty(code: int, max_depth: int = 30) -> str:
    if max_depth <= 0:
        return "..."
    if code == 0:
        return "T"
    if code == 1:
        return "HALT_BOT"
    if code == 2:
        return "⊥"
    if code < 8:
        return f"T{code}"
    q, tag = divmod(code - 8, 8)
    t, x = cUnpair(q)
    if tag == 0:
        if t == cF:
            return f"¬({pretty(x, max_depth - 1)})"
        return f"({pretty(x, max_depth - 1)} → {pretty(t, max_depth - 1)})"
    if tag == 1:
        return f"(∀v{t}. {pretty(x, max_depth - 1)})"
    if tag == 2:
        return f"(v{t} ∉ v{x})"
    if tag == 3:
        return f"(v{x} ≠ v{t})"
    if tag == 4:
        return f"J(v{x}, v{t})"
    if tag == 5:
        return f"EJ({pretty(x, max_depth - 1)} || {pretty(t, max_depth - 1)})"
    if tag == 6:
        return f"ET[{t}]({pretty(x, max_depth - 1)})"
    return f"EK({pretty(x, max_depth - 1)} ;; {pretty(t, max_depth - 1)})"


# ---------------------------------------------------------------------------
# Axioms of C_{0#} (Streamlined v6)
# ---------------------------------------------------------------------------

def cAxA16(a: int, d: int, h: int) -> int:
    return cI(cQ(h, cI(cI(cQ(h, a), cF), d)), cI(cI(cQ(h, d), cF), a))


def cAxA5p(a: int, d: int, h: int) -> int:
    return cI(cQ(d, cQ(a, h)), cQ(a, cQ(d, h)))


def cAxA2(d: int, h: int) -> int:
    return cI(cQ(h, cE(d, h)), cF)


def cAxA7(a: int, d: int, h: int, u: int) -> int:
    return cI(cI(cI(a, u), d), cI(cI(d, a), cI(h, a)))


def cVM_M(a: int, d: int, h: int) -> int:
    return cI(cM(d, h), cQ(a, cM(d, h)))


def cVM_J(a: int, d: int, h: int) -> int:
    return cI(cJ(d, h), cQ(a, cJ(d, h)))


def cA34_M(a: int, d: int, h: int) -> int:
    return cI(
        cI(cQ(a, cI(cM(a, h), cM(a, d))), cI(cQ(a, cI(cM(h, a), cM(d, a))), cF)),
        cE(d, h),
    )


def cA34_J(a: int, d: int, h: int) -> int:
    return cI(
        cI(cQ(a, cI(cJ(a, h), cJ(a, d))), cI(cQ(a, cI(cJ(h, a), cJ(d, a))), cF)),
        cE(d, h),
    )


def cSubQ(a: int, d: int, h: int) -> int:
    return cQ(a, cI(cM(h, a), cM(d, a)))


def cHB(a: int, h: int) -> int:
    return cQ(h, cI(a, cI(cQ(h, cI(a, cM(a, h))), cF)))


def cAllSubB(a: int, d: int, h: int) -> int:
    return cQ(d, cI(cSubQ(a, d, h), cHB(a, h)))


def cHS(a: int, d: int, h: int) -> int:
    return cQ(d, cI(a, cI(cAllSubB(a, d, h), cF)))


def cHP(a: int, d: int, h: int) -> int:
    return cQ(h, cI(cHS(a, d, h), cM(a, h)))


def cCoreSub(a: int, d: int, h: int) -> int:
    return cQ(a, cI(cAllSubB(a, d, h), cI(cHP(a, d, h), cF)))


def cAxExt(a: int, d: int, h: int) -> int:
    return cI(cSubQ(a, d, h), cI(cSubQ(a, h, d), cNot(cE(d, h))))


def cAxFound(a: int, d: int, h: int) -> int:
    disj = cQ(a, cI(cNot(cM(d, a)), cM(h, a)))
    return cI(cQ(h, cI(disj, cM(d, h))), cQ(h, cM(d, h)))


def cAxJRange(a: int, d: int, h: int) -> int:
    return cI(cJ(d, h), cNot(cQ(a, cNot(cJ(h, a)))))


def cAxMTrans(a: int, d: int, h: int) -> int:
    return cI(cJ(d, a), cI(cNot(cM(d, h)), cNot(cQ(a, cNot(cJ(h, a))))))


def cAxMCover(a: int, d: int, h: int) -> int:
    """(forall h in d. exists a. J(h, a)) -> exists h in M. d <= h (uses SubQ(a, d, h)!)."""
    all_in_m = cQ(h, cI(cNot(cM(d, h)), cNot(cQ(a, cNot(cJ(h, a))))))
    ex_cover = cNot(cQ(h, cQ(a, cI(cJ(h, a), cNot(cSubQ(a, d, h))))))
    return cI(all_in_m, ex_cover)


def cAxMoveRank(a: int, d: int, h: int) -> int:
    """exists h, a. (J(h, a) & h in a). Sound whenever a != h! Implies rank(h) < rank(j(h)) = j(rank(h))!"""
    return cNot(cQ(h, cQ(a, cI(cJ(h, a), cM(a, h)))))


def cSepM_inner(a: int, d: int, h: int) -> int:
    """Negation of: exists v_h in M. forall v_a. (v_a notin v_h <-> (d -> v_a notin v_0))."""
    ns = cI(d, cM(0, a))
    return cQ(h, cQ(a, cI(cJ(h, a), cI(cQ(a, cI(cM(h, a), ns)), cNot(cQ(a, cI(ns, cM(h, a))))))))


def cAxEBot() -> int:
    return cEJ(cF, cF)


def cAxEExportSepM(a: int, d: int, h: int) -> int:
    """Fused EExport + ESepM: EJ(d, h) -> ET[cI(d, h)]( (d -> h) & SepM(a, d, h) ).
    Note cI(d, h) is ALWAYS even (0 mod 8) and > max(d, 0)!"""
    return cI(cEJ(d, h), cET(cI(d, h), cNot(cI(cI(d, h), cSepM_inner(a, d, h)))))


def cAxEWrapJ0(d: int) -> int:
    return cI(cET(0, d), d)


def cAxEWrapJStep(n: int, d: int) -> int:
    """For any n, d: ET[2n + 2](d) -> ET[2n](J(2n, 2n + 1) -> d)."""
    return cI(cET(2 * n + 2, d), cET(2 * n, cI(cJ(2 * n, 2 * n + 1), d)))


def cAxEAll(n: int, d: int, h: int) -> int:
    qL = cQ(2 * n, cQ(2 * n + 1, cI(cJ(2 * n, 2 * n + 1), d)))
    qR = cQ(2 * n, cQ(2 * n + 1, cI(cJ(2 * n + 1, 2 * n), h)))
    return cI(cEJ(d, h), cEJ(qL, qR))


def cAxEAtom(u: int, v: int) -> int:
    return cEJ(cM(2 * u, 2 * v), cM(2 * u + 1, 2 * v + 1))


def cAxEImp1(a: int, d: int, h: int) -> int:
    return cI(cEJ(a, d), cEK(cI(h, d), cI(a, h)))


def cAxEImp2(a: int, u: int, d2: int, h2: int) -> int:
    return cI(cEJ(u, h2), cI(cEK(cI(u, a), d2), cEJ(d2, cI(a, h2))))


# Default axiom order (may be permuted without changing logical equivalence!)
G0SHARP_AXIOM_NAMES = [
    "VM_M", "VM_J", "A34_M", "A34_J", "Ext", "Found",
    "JRange", "MTrans", "MCover", "MoveRank",
    "EBot", "EExportSepM", "EWrapJ0",
]


def cAxG0Sharp(a: int, d: int, h: int, ax_order: Optional[Tuple[int, ...]] = None) -> int:
    axs = [
        cVM_M(a, d, h),
        cVM_J(a, d, h),
        cA34_M(a, d, h),
        cA34_J(a, d, h),
        cAxExt(a, d, h),
        cAxFound(a, d, h),
        cAxJRange(a, d, h),
        cAxMTrans(a, d, h),
        cAxMCover(a, d, h),
        cAxMoveRank(a, d, h),
        cAxEBot(),
        cAxEExportSepM(a, d, h),
        cAxEWrapJ0(d),
    ]
    if ax_order is not None:
        axs = [axs[i] for i in ax_order]
    body = cCoreSub(a, d, h)
    for ax in reversed(axs):
        body = cI(ax, body)
    return cNot(body)


@dataclass
class Store0Sharp:
    np: int
    t: int
    w: int
    d: int
    h: int
    pl: int


def step_0sharp(
    st: Store0Sharp,
    ax_order: Optional[Tuple[int, ...]] = None,
    inject_contradiction: bool = False,
) -> Optional[Store0Sharp]:
    np, t, w, d, h, pl = st.np, st.t, st.w, st.d, st.h, st.pl

    if pl == 0:
        np_n = np + 1
        tag = 0
        pl_n = np
    else:
        np_n = np
        tag, pl_n = cUnpair(pl - 1)

    if tag == 0:
        if t + h == 1:
            return None
        return Store0Sharp(np_n, h, cSnd(w), d, cFst(w), pl_n)

    if tag == 1:
        x, pl2 = cUnpair(pl_n)
        d2 = d + x
        if h == cI(t, d2):
            return Store0Sharp(np_n, d2, cPair(0, w), d2, 0, pl2)
        else:
            return Store0Sharp(np_n, 0, w, d2, 0, pl2)

    if tag == 2:
        # EIMP2 + EWrapJStep + EAll + guarded EAtom (shares 2-way guard tail with AX!)
        a, pl1 = cUnpair(pl_n)
        y, pl2 = cUnpair(pl1)
        x, pl3 = cUnpair(pl2)
        u = d
        h2 = h + y
        d2 = u + x
        w0 = cPair(t, w)
        w1 = cPair(cAxEImp2(a, u, d2, h2), w0)
        w2 = cPair(cAxEWrapJStep(a, d2), w1)
        w3 = cPair(cAxEAll(a, d2, h2), w2)
        out = cAxEAtom(a, d2) if (2 * a != h2 and a != d2) else 0
        return Store0Sharp(np_n, out, w3, 0, 0, pl3)

    # tag >= 3: AX (a = tag - 3)
    a = tag - 3
    y, pl1 = cUnpair(pl_n)
    x, pl2 = cUnpair(pl1)
    u = d
    d2 = u + x
    h2 = h + y

    w0 = cPair(t, w)
    w1 = cPair(cQ(u, h), w0)
    w2 = cPair(cAxA7(a, d2, h2, u), w1)
    w3 = cPair(cAxA2(d2, h2), w2)
    w4 = cPair(cAxA5p(a, d2, h2), w3)
    w5 = cPair(cAxA16(a, d2, h2), w4)
    w6 = cPair(cAxEImp1(a, d2, h2), w5)
    if a != h2 and a != d2:
        out = 1 if inject_contradiction else cAxG0Sharp(a, d2, h2, ax_order=ax_order)
    else:
        out = 0
    return Store0Sharp(np_n, out, w6, 0, 0, pl2)


if __name__ == "__main__":
    print("MCover(3,4,5)     =", pretty(cAxMCover(3, 4, 5)))
    print("MoveRank(3,4,5)   =", pretty(cAxMoveRank(3, 4, 5)))
    print("EExportSepM(2,d,h)=", pretty(cAxEExportSepM(2, cM(0, 2), cM(1, 3))))
    print("EWrapJStep(1,d)   =", pretty(cAxEWrapJStep(1, 10)))
    print("EWrapJ0(d)        =", pretty(cAxEWrapJ0(10)))
    print("EAll(1,d,h)       =", pretty(cAxEAll(1, 10, 11)))
    print("EAtom(1,2)        =", pretty(cAxEAtom(1, 2)))
    print("EImp1(1,2,3)      =", pretty(cAxEImp1(1, 2, 3)))
    print("EImp2(1,2,3,4)    =", pretty(cAxEImp2(1, 2, 3, 4)))
    print("OK!")
