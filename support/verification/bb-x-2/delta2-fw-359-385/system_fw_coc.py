#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Self-contained System F_omega and Calculus of Constructions (CoC) type checkers,
computational type erasers, BLC encoder, normal-order beta reducer, and Delta_2 reducer.

Zero external dependencies (Python 3 stdlib only).
"""
from __future__ import annotations

from dataclasses import dataclass
import sys
from typing import Optional

sys.setrecursionlimit(25000)

# =============================================================================
# PART 1: SYSTEM F_OMEGA TYPE CHECKER (ARBITRARY KIND ORDER)
# =============================================================================


@dataclass(frozen=True)
class Kind:
    pass


@dataclass(frozen=True)
class KStar(Kind):
    def __repr__(self) -> str:
        return "*"


@dataclass(frozen=True)
class KArr(Kind):
    dom: Kind
    cod: Kind

    def __repr__(self) -> str:
        d = f"({self.dom})" if isinstance(self.dom, KArr) else repr(self.dom)
        return f"{d} -> {self.cod}"


STAR = KStar()
K_1 = KArr(STAR, STAR)            # * -> *                  (order 1)
K_2 = KArr(K_1, K_1)              # (* -> *) -> (* -> *)    (order 2)


@dataclass(frozen=True)
class Ty:
    pass


@dataclass(frozen=True)
class TVar(Ty):
    name: str


@dataclass(frozen=True)
class TArr(Ty):
    dom: Ty
    cod: Ty


@dataclass(frozen=True)
class TForall(Ty):
    var: str
    kind: Kind
    body: Ty


@dataclass(frozen=True)
class TAbs(Ty):
    var: str
    kind: Kind
    body: Ty


@dataclass(frozen=True)
class TApp(Ty):
    fn: Ty
    arg: Ty


def arr(*tys: Ty) -> Ty:
    assert len(tys) >= 2
    res = tys[-1]
    for t in reversed(tys[:-1]):
        res = TArr(t, res)
    return res


def forall(v: str, body: Ty, k: Kind = STAR) -> Ty:
    return TForall(v, k, body)


def tabs(v: str, body: Ty, k: Kind = STAR) -> Ty:
    return TAbs(v, k, body)


_fc = 0


def _fresh(base: str = "t") -> str:
    global _fc
    _fc += 1
    return f"{base}${_fc}"


def ftv(ty: Ty) -> set[str]:
    if isinstance(ty, TVar):
        return {ty.name}
    if isinstance(ty, TArr):
        return ftv(ty.dom) | ftv(ty.cod)
    if isinstance(ty, (TForall, TAbs)):
        return ftv(ty.body) - {ty.var}
    if isinstance(ty, TApp):
        return ftv(ty.fn) | ftv(ty.arg)
    raise TypeError(ty)


def tsubst(ty: Ty, x: str, rep: Ty) -> Ty:
    if isinstance(ty, TVar):
        return rep if ty.name == x else ty
    if isinstance(ty, TArr):
        return TArr(tsubst(ty.dom, x, rep), tsubst(ty.cod, x, rep))
    if isinstance(ty, TApp):
        return TApp(tsubst(ty.fn, x, rep), tsubst(ty.arg, x, rep))
    if isinstance(ty, (TForall, TAbs)):
        if ty.var == x:
            return ty
        v, b = ty.var, ty.body
        if v in ftv(rep):
            nv = _fresh(v)
            b = tsubst(b, v, TVar(nv))
            v = nv
        nb = tsubst(b, x, rep)
        return TForall(v, ty.kind, nb) if isinstance(ty, TForall) else TAbs(v, ty.kind, nb)
    raise TypeError(ty)


def tnorm(ty: Ty) -> Ty:
    if isinstance(ty, TVar):
        return ty
    if isinstance(ty, TArr):
        return TArr(tnorm(ty.dom), tnorm(ty.cod))
    if isinstance(ty, TForall):
        return TForall(ty.var, ty.kind, tnorm(ty.body))
    if isinstance(ty, TAbs):
        return TAbs(ty.var, ty.kind, tnorm(ty.body))
    if isinstance(ty, TApp):
        fn = tnorm(ty.fn)
        arg = tnorm(ty.arg)
        if isinstance(fn, TAbs):
            return tnorm(tsubst(fn.body, fn.var, arg))
        return TApp(fn, arg)
    raise TypeError(ty)


def _t_db(ty: Ty, env: dict[str, int], depth: int):
    if isinstance(ty, TVar):
        return ("V", depth - 1 - env[ty.name]) if ty.name in env else ("F", ty.name)
    if isinstance(ty, TArr):
        return ("->", _t_db(ty.dom, env, depth), _t_db(ty.cod, env, depth))
    if isinstance(ty, TApp):
        return ("@", _t_db(ty.fn, env, depth), _t_db(ty.arg, env, depth))
    if isinstance(ty, (TForall, TAbs)):
        nenv = dict(env)
        nenv[ty.var] = depth
        tag = "FA" if isinstance(ty, TForall) else "LA"
        return (tag, ty.kind, _t_db(ty.body, nenv, depth + 1))
    raise TypeError(ty)


def type_eq(t1: Ty, t2: Ty) -> bool:
    return _t_db(tnorm(t1), {}, 0) == _t_db(tnorm(t2), {}, 0)


def check_kind(ty: Ty, kenv: dict[str, Kind]) -> Kind:
    if isinstance(ty, TVar):
        if ty.name not in kenv:
            raise TypeError(f"Unbound type variable: {ty.name}")
        return kenv[ty.name]
    if isinstance(ty, TArr):
        if check_kind(ty.dom, kenv) != STAR or check_kind(ty.cod, kenv) != STAR:
            raise TypeError(f"Arrow domain/codomain must have kind *: {ty}")
        return STAR
    if isinstance(ty, TForall):
        nkenv = dict(kenv)
        nkenv[ty.var] = ty.kind
        if check_kind(ty.body, nkenv) != STAR:
            raise TypeError(f"Forall body must have kind *: {ty}")
        return STAR
    if isinstance(ty, TAbs):
        nkenv = dict(kenv)
        nkenv[ty.var] = ty.kind
        return KArr(ty.kind, check_kind(ty.body, nkenv))
    if isinstance(ty, TApp):
        kf = check_kind(ty.fn, kenv)
        ka = check_kind(ty.arg, kenv)
        if not isinstance(kf, KArr) or kf.dom != ka:
            raise TypeError(f"Kind mismatch in TApp: {kf} vs {ka}")
        return kf.cod
    raise TypeError(ty)


@dataclass(frozen=True)
class Term:
    pass


@dataclass(frozen=True)
class Var(Term):
    name: str


@dataclass(frozen=True)
class Lam(Term):
    var: str
    ty: Ty
    body: Term


@dataclass(frozen=True)
class App(Term):
    fn: Term
    arg: Term


@dataclass(frozen=True)
class TLam(Term):
    var: str
    kind: Kind
    body: Term


@dataclass(frozen=True)
class TAppTerm(Term):
    fn: Term
    ty_arg: Ty


def app(f: Term, *xs: Term) -> Term:
    res = f
    for x in xs:
        res = App(res, x)
    return res


def tlam(v: str, body: Term, k: Kind = STAR) -> Term:
    return TLam(v, k, body)


def tapp(f: Term, *tys: Ty) -> Term:
    res = f
    for t in tys:
        res = TAppTerm(res, t)
    return res


def term_tsubst(tm: Term, x: str, rep: Ty) -> Term:
    if isinstance(tm, Var):
        return tm
    if isinstance(tm, Lam):
        return Lam(tm.var, tsubst(tm.ty, x, rep), term_tsubst(tm.body, x, rep))
    if isinstance(tm, App):
        return App(term_tsubst(tm.fn, x, rep), term_tsubst(tm.arg, x, rep))
    if isinstance(tm, TAppTerm):
        return TAppTerm(term_tsubst(tm.fn, x, rep), tsubst(tm.ty_arg, x, rep))
    if isinstance(tm, TLam):
        if tm.var == x:
            return tm
        v, b = tm.var, tm.body
        if v in ftv(rep):
            nv = _fresh(v)
            b = term_tsubst(b, v, TVar(nv))
            v = nv
        return TLam(v, tm.kind, term_tsubst(b, x, rep))
    raise TypeError(tm)


def typecheck_fw(tm: Term, kenv: Optional[dict[str, Kind]] = None, tenv: Optional[dict[str, Ty]] = None) -> Ty:
    kenv = {} if kenv is None else kenv
    tenv = {} if tenv is None else tenv
    if isinstance(tm, Var):
        if tm.name not in tenv:
            raise TypeError(f"Unbound term variable: {tm.name}")
        return tenv[tm.name]
    if isinstance(tm, Lam):
        if check_kind(tm.ty, kenv) != STAR:
            raise TypeError(f"Lambda parameter type must have kind *: {tm.ty}")
        ntenv = dict(tenv)
        ntenv[tm.var] = tnorm(tm.ty)
        return TArr(tnorm(tm.ty), typecheck_fw(tm.body, kenv, ntenv))
    if isinstance(tm, App):
        tf = tnorm(typecheck_fw(tm.fn, kenv, tenv))
        ta = tnorm(typecheck_fw(tm.arg, kenv, tenv))
        if not isinstance(tf, TArr):
            raise TypeError(f"Application of non-function type: {tf}")
        if not type_eq(tf.dom, ta):
            raise TypeError(f"Argument type mismatch:\n  expected {tf.dom}\n  got      {ta}")
        return tf.cod
    if isinstance(tm, TLam):
        v, b = tm.var, tm.body
        used = set(kenv.keys())
        for t in tenv.values():
            used |= ftv(t)
        if v in used:
            nv = _fresh(v)
            b = term_tsubst(b, v, TVar(nv))
            v = nv
        nkenv = dict(kenv)
        nkenv[v] = tm.kind
        return TForall(v, tm.kind, typecheck_fw(b, nkenv, tenv))
    if isinstance(tm, TAppTerm):
        tf = tnorm(typecheck_fw(tm.fn, kenv, tenv))
        if not isinstance(tf, TForall):
            raise TypeError(f"Type application of non-forall type: {tf}")
        ka = check_kind(tm.ty_arg, kenv)
        if ka != tf.kind:
            raise TypeError(f"Kind mismatch in TAppTerm: expected {tf.kind}, got {ka}")
        return tnorm(tsubst(tf.body, tf.var, tnorm(tm.ty_arg)))
    raise TypeError(tm)


# =============================================================================
# PART 2: CALCULUS OF CONSTRUCTIONS (CoC = lambda-C PTS KERNEL)
# =============================================================================
# Sorts: {"*", "Box"}; Axiom: * : Box; Rules: (*,*), (Box,*), (Box,Box), (*,Box).


@dataclass(frozen=True)
class CExpr:
    pass


@dataclass(frozen=True)
class CSort(CExpr):
    name: str


@dataclass(frozen=True)
class CVar(CExpr):
    name: str


@dataclass(frozen=True)
class CPi(CExpr):
    var: str
    dom: CExpr
    cod: CExpr


@dataclass(frozen=True)
class CLam(CExpr):
    var: str
    dom: CExpr
    body: CExpr


@dataclass(frozen=True)
class CApp(CExpr):
    fn: CExpr
    arg: CExpr


C_STAR = CSort("*")
C_BOX = CSort("Box")


def c_arr(a: CExpr, b: CExpr) -> CExpr:
    return CPi("_", a, b)


def c_fv(e: CExpr) -> set[str]:
    if isinstance(e, CSort):
        return set()
    if isinstance(e, CVar):
        return {e.name}
    if isinstance(e, CApp):
        return c_fv(e.fn) | c_fv(e.arg)
    if isinstance(e, CPi):
        return c_fv(e.dom) | (c_fv(e.cod) - {e.var})
    if isinstance(e, CLam):
        return c_fv(e.dom) | (c_fv(e.body) - {e.var})
    raise TypeError(e)


def c_subst(e: CExpr, x: str, rep: CExpr) -> CExpr:
    if isinstance(e, CSort):
        return e
    if isinstance(e, CVar):
        return rep if e.name == x else e
    if isinstance(e, CApp):
        return CApp(c_subst(e.fn, x, rep), c_subst(e.arg, x, rep))
    if isinstance(e, (CPi, CLam)):
        nd = c_subst(e.dom, x, rep)
        body = e.cod if isinstance(e, CPi) else e.body
        if e.var == x:
            return CPi(e.var, nd, body) if isinstance(e, CPi) else CLam(e.var, nd, body)
        v = e.var
        if v in c_fv(rep):
            nv = _fresh(v)
            body = c_subst(body, v, CVar(nv))
            v = nv
        nb = c_subst(body, x, rep)
        return CPi(v, nd, nb) if isinstance(e, CPi) else CLam(v, nd, nb)
    raise TypeError(e)


def c_whnf(e: CExpr, fuel: int = 50000) -> CExpr:
    cur = e
    for _ in range(fuel):
        if isinstance(cur, CApp):
            fn = c_whnf(cur.fn, fuel)
            if isinstance(fn, CLam):
                cur = c_subst(fn.body, fn.var, cur.arg)
                continue
            return CApp(fn, cur.arg)
        return cur
    raise RuntimeError("CoC WHNF fuel exceeded")


def c_conv(e1: CExpr, e2: CExpr) -> bool:
    if e1 == e2:
        return True
    w1, w2 = c_whnf(e1), c_whnf(e2)
    if w1 == w2:
        return True
    if isinstance(w1, CSort) and isinstance(w2, CSort):
        return w1.name == w2.name
    if isinstance(w1, CVar) and isinstance(w2, CVar):
        return w1.name == w2.name
    if isinstance(w1, CApp) and isinstance(w2, CApp):
        return c_conv(w1.fn, w2.fn) and c_conv(w1.arg, w2.arg)
    if isinstance(w1, CPi) and isinstance(w2, CPi):
        if not c_conv(w1.dom, w2.dom):
            return False
        nv = _fresh("p")
        return c_conv(c_subst(w1.cod, w1.var, CVar(nv)), c_subst(w2.cod, w2.var, CVar(nv)))
    if isinstance(w1, CLam) and isinstance(w2, CLam):
        if not c_conv(w1.dom, w2.dom):
            return False
        nv = _fresh("l")
        return c_conv(c_subst(w1.body, w1.var, CVar(nv)), c_subst(w2.body, w2.var, CVar(nv)))
    return False


def typecheck_coc(e: CExpr, ctx: Optional[dict[str, CExpr]] = None) -> CExpr:
    ctx = {} if ctx is None else ctx
    if isinstance(e, CSort):
        if e.name == "*":
            return C_BOX
        raise TypeError("Box has no type in CoC")
    if isinstance(e, CVar):
        if e.name not in ctx:
            raise TypeError(f"Unbound CoC variable: {e.name}")
        return ctx[e.name]
    if isinstance(e, CPi):
        s1 = c_whnf(typecheck_coc(e.dom, ctx))
        if not isinstance(s1, CSort):
            raise TypeError(f"Pi domain is not a sort: {s1}")
        v, cod = e.var, e.cod
        used = set(ctx.keys())
        for t in ctx.values():
            used |= c_fv(t)
        if v in used:
            nv = _fresh(v)
            cod = c_subst(cod, v, CVar(nv))
            v = nv
        nctx = dict(ctx)
        nctx[v] = e.dom
        s2 = c_whnf(typecheck_coc(cod, nctx))
        if not isinstance(s2, CSort):
            raise TypeError(f"Pi codomain is not a sort: {s2}")
        return s2
    if isinstance(e, CLam):
        s1 = c_whnf(typecheck_coc(e.dom, ctx))
        if not isinstance(s1, CSort):
            raise TypeError(f"Lambda domain is not a sort: {s1}")
        v, body = e.var, e.body
        used = set(ctx.keys())
        for t in ctx.values():
            used |= c_fv(t)
        if v in used:
            nv = _fresh(v)
            body = c_subst(body, v, CVar(nv))
            v = nv
        nctx = dict(ctx)
        nctx[v] = e.dom
        cod_ty = typecheck_coc(body, nctx)
        pi_ty = CPi(v, e.dom, cod_ty)
        s_pi = c_whnf(typecheck_coc(pi_ty, ctx))
        if not isinstance(s_pi, CSort):
            raise TypeError(f"Lambda type is not well-sorted: {pi_ty}")
        return pi_ty
    if isinstance(e, CApp):
        tf = c_whnf(typecheck_coc(e.fn, ctx))
        if not isinstance(tf, CPi):
            raise TypeError(f"CoC application of non-Pi type: {tf}")
        ta = typecheck_coc(e.arg, ctx)
        if not c_conv(tf.dom, ta):
            raise TypeError(f"CoC argument mismatch:\n  expected {tf.dom}\n  got      {ta}")
        return c_subst(tf.cod, tf.var, e.arg)
    raise TypeError(e)


def fw_kind_to_coc(k: Kind) -> CExpr:
    if isinstance(k, KStar):
        return C_STAR
    if isinstance(k, KArr):
        return c_arr(fw_kind_to_coc(k.dom), fw_kind_to_coc(k.cod))
    raise TypeError(k)


def fw_ty_to_coc(ty: Ty) -> CExpr:
    if isinstance(ty, TVar):
        return CVar(ty.name)
    if isinstance(ty, TArr):
        return c_arr(fw_ty_to_coc(ty.dom), fw_ty_to_coc(ty.cod))
    if isinstance(ty, TForall):
        return CPi(ty.var, fw_kind_to_coc(ty.kind), fw_ty_to_coc(ty.body))
    if isinstance(ty, TAbs):
        return CLam(ty.var, fw_kind_to_coc(ty.kind), fw_ty_to_coc(ty.body))
    if isinstance(ty, TApp):
        return CApp(fw_ty_to_coc(ty.fn), fw_ty_to_coc(ty.arg))
    raise TypeError(ty)


def fw_term_to_coc(tm: Term) -> CExpr:
    if isinstance(tm, Var):
        return CVar(tm.name)
    if isinstance(tm, Lam):
        return CLam(tm.var, fw_ty_to_coc(tm.ty), fw_term_to_coc(tm.body))
    if isinstance(tm, App):
        return CApp(fw_term_to_coc(tm.fn), fw_term_to_coc(tm.arg))
    if isinstance(tm, TLam):
        return CLam(tm.var, fw_kind_to_coc(tm.kind), fw_term_to_coc(tm.body))
    if isinstance(tm, TAppTerm):
        return CApp(fw_term_to_coc(tm.fn), fw_ty_to_coc(tm.ty_arg))
    raise TypeError(tm)


def build_coc_dependent_eq():
    """Dependent Leibniz equality Eq : Pi A:*. A -> A -> * and refl (using PTS rule (*, Box))."""
    Nat_C = CPi("a", C_STAR, c_arr(c_arr(CVar("a"), CVar("a")), c_arr(CVar("a"), CVar("a"))))
    Eq_C = CLam("A", C_STAR, CLam("x", CVar("A"), CLam("y", CVar("A"),
               CPi("P", c_arr(CVar("A"), C_STAR), c_arr(CApp(CVar("P"), CVar("x")), CApp(CVar("P"), CVar("y")))))))
    refl_C = CLam("A", C_STAR, CLam("x", CVar("A"),
                 CLam("P", c_arr(CVar("A"), C_STAR), CLam("px", CApp(CVar("P"), CVar("x")), CVar("px")))))
    return Nat_C, Eq_C, refl_C


# =============================================================================
# PART 3: TYPE ERASURE, BLC ENCODING, BETA REDUCTION, AND DELTA_2 REDUCTION
# =============================================================================


@dataclass(frozen=True)
class UTerm:
    pass


@dataclass(frozen=True)
class UVar(UTerm):
    idx: int


@dataclass(frozen=True)
class UAbs(UTerm):
    body: UTerm


@dataclass(frozen=True)
class UApp(UTerm):
    fn: UTerm
    arg: UTerm


def erase_fw(tm: Term, env: tuple[str, ...] = ()) -> UTerm:
    if isinstance(tm, Var):
        return UVar(env.index(tm.name))
    if isinstance(tm, Lam):
        return UAbs(erase_fw(tm.body, (tm.var,) + env))
    if isinstance(tm, App):
        return UApp(erase_fw(tm.fn, env), erase_fw(tm.arg, env))
    if isinstance(tm, TLam):
        return erase_fw(tm.body, env)
    if isinstance(tm, TAppTerm):
        return erase_fw(tm.fn, env)
    raise TypeError(tm)


def typecheck_and_erase_coc(
    e: CExpr,
    ctx: Optional[dict[str, CExpr]] = None,
    env: tuple[str, ...] = (),
) -> tuple[CExpr, Optional[UTerm]]:
    """Single-pass CoC PTS type checker and computational type eraser."""
    ctx = {} if ctx is None else ctx
    if isinstance(e, CSort):
        if e.name == "*":
            return C_BOX, None
        raise TypeError("Box has no type in CoC")
    if isinstance(e, CVar):
        if e.name not in ctx:
            raise TypeError(f"Unbound CoC variable: {e.name}")
        return ctx[e.name], (UVar(env.index(e.name)) if e.name in env else None)
    if isinstance(e, CPi):
        s1_raw, _ = typecheck_and_erase_coc(e.dom, ctx, env)
        s1 = c_whnf(s1_raw)
        if not isinstance(s1, CSort):
            raise TypeError(f"Pi domain is not a sort: {s1}")
        v, cod = e.var, e.cod
        used = set(ctx.keys())
        for t in ctx.values():
            used |= c_fv(t)
        if v in used:
            nv = _fresh(v)
            cod = c_subst(cod, v, CVar(nv))
            v = nv
        nctx = dict(ctx)
        nctx[v] = e.dom
        s2_raw, _ = typecheck_and_erase_coc(cod, nctx, env)
        s2 = c_whnf(s2_raw)
        if not isinstance(s2, CSort):
            raise TypeError(f"Pi codomain is not a sort: {s2}")
        return s2, None
    if isinstance(e, CLam):
        s1_raw, _ = typecheck_and_erase_coc(e.dom, ctx, env)
        s1 = c_whnf(s1_raw)
        if not isinstance(s1, CSort):
            raise TypeError(f"Lambda domain is not a sort: {s1}")
        v, body = e.var, e.body
        used = set(ctx.keys())
        for t in ctx.values():
            used |= c_fv(t)
        if v in used:
            nv = _fresh(v)
            body = c_subst(body, v, CVar(nv))
            v = nv
        nctx = dict(ctx)
        nctx[v] = e.dom
        is_term_binder = (s1 == C_STAR)
        nenv = ((v,) + env) if is_term_binder else env
        cod_ty, u_body = typecheck_and_erase_coc(body, nctx, nenv)
        pi_ty = CPi(v, e.dom, cod_ty)
        s2_raw, _ = typecheck_and_erase_coc(cod_ty, nctx, env)
        if not isinstance(c_whnf(s2_raw), CSort):
            raise TypeError(f"Lambda type is not well-sorted: {pi_ty}")
        u_res = (UAbs(u_body) if is_term_binder else u_body) if u_body is not None else None
        return pi_ty, u_res
    if isinstance(e, CApp):
        tf_raw, u_fn = typecheck_and_erase_coc(e.fn, ctx, env)
        tf = c_whnf(tf_raw)
        if not isinstance(tf, CPi):
            raise TypeError(f"CoC application of non-Pi type: {tf}")
        ta, u_arg = typecheck_and_erase_coc(e.arg, ctx, env)
        if not c_conv(tf.dom, ta):
            raise TypeError(f"CoC argument mismatch:\n  expected {tf.dom}\n  got      {ta}")
        res_ty = c_subst(tf.cod, tf.var, e.arg)
        if u_fn is None:
            return res_ty, None
        if u_arg is None:
            return res_ty, u_fn
        return res_ty, UApp(u_fn, u_arg)
    raise TypeError(e)


def encode_blc(u: UTerm) -> str:
    if isinstance(u, UVar):
        return "1" * (u.idx + 1) + "0"
    if isinstance(u, UAbs):
        return "00" + encode_blc(u.body)
    if isinstance(u, UApp):
        return "01" + encode_blc(u.fn) + encode_blc(u.arg)
    raise TypeError(u)


def ushift(u: UTerm, d: int, c: int = 0) -> UTerm:
    if isinstance(u, UVar):
        return UVar(u.idx + d) if u.idx >= c else u
    if isinstance(u, UAbs):
        return UAbs(ushift(u.body, d, c + 1))
    if isinstance(u, UApp):
        return UApp(ushift(u.fn, d, c), ushift(u.arg, d, c))
    raise TypeError(u)


def usubst(u: UTerm, idx: int, val: UTerm) -> UTerm:
    if isinstance(u, UVar):
        if u.idx == idx:
            return val
        return UVar(u.idx - 1) if u.idx > idx else u
    if isinstance(u, UAbs):
        return UAbs(usubst(u.body, idx + 1, ushift(val, 1)))
    if isinstance(u, UApp):
        return UApp(usubst(u.fn, idx, val), usubst(u.arg, idx, val))
    raise TypeError(u)


def beta_step(u: UTerm) -> Optional[UTerm]:
    if isinstance(u, UVar):
        return None
    if isinstance(u, UAbs):
        nb = beta_step(u.body)
        return UAbs(nb) if nb is not None else None
    if isinstance(u, UApp):
        if isinstance(u.fn, UAbs):
            return usubst(u.fn.body, 0, u.arg)
        nf = beta_step(u.fn)
        if nf is not None:
            return UApp(nf, u.arg)
        na = beta_step(u.arg)
        if na is not None:
            return UApp(u.fn, na)
        return None
    raise TypeError(u)


def norm_lambda(u: UTerm, max_steps: int = 200000) -> tuple[UTerm, int]:
    cur = u
    for s in range(max_steps):
        nxt = beta_step(cur)
        if nxt is None:
            return cur, s
        cur = nxt
    raise RuntimeError("Beta reduction step limit exceeded")


def decode_cnat(u: UTerm) -> Optional[int]:
    F_tok, X_tok = UVar(100000), UVar(100001)
    nf, _ = norm_lambda(UApp(UApp(u, F_tok), X_tok))
    cur, n = nf, 0
    while isinstance(cur, UApp) and cur.fn == F_tok:
        n += 1
        cur = cur.arg
    return n if cur == X_tok else None


@dataclass(frozen=True)
class CTerm:
    pass


@dataclass(frozen=True)
class CComb(CTerm):
    name: str


@dataclass(frozen=True)
class CVarC(CTerm):
    idx: int


@dataclass(frozen=True)
class CAppC(CTerm):
    fn: CTerm
    arg: CTerm


D_C = CComb("0")
K_D = CAppC(D_C, D_C)
I_D = CAppC(CAppC(D_C, CAppC(D_C, K_D)), D_C)
S_D = CAppC(CAppC(D_C, CAppC(D_C, CAppC(K_D, D_C))), D_C)


def d_s1(x: CTerm) -> CTerm:
    return CAppC(D_C, CAppC(D_C, x))


def d2_polish(t: CTerm) -> str:
    if isinstance(t, CComb):
        return "0"
    assert isinstance(t, CAppC)
    return "1" + d2_polish(t.fn) + d2_polish(t.arg)


def _spine(t: CTerm):
    args = []
    while isinstance(t, CAppC):
        args.append(t.arg)
        t = t.fn
    args.reverse()
    return t, args


def reduce_d2_whnf(t: CTerm, max_steps: int = 300000) -> tuple[CTerm, int]:
    cur, steps = t, 0
    while steps < max_steps:
        h, args = _spine(cur)
        if h == D_C and len(args) >= 3:
            a, y, z = args[0], args[1], args[2]
            a_w, sa = reduce_d2_whnf(a, max_steps - steps)
            steps += sa
            if a_w == D_C:
                res = y
            elif isinstance(a_w, CAppC) and a_w.fn == D_C:
                res = CAppC(CAppC(a_w.arg, z), CAppC(y, z))
            else:
                return cur, steps
            for r in args[3:]:
                res = CAppC(res, r)
            cur = res
            steps += 1
            continue
        return cur, steps
    raise RuntimeError("Delta_2 WHNF step limit exceeded")


def eval_d2_cnat(t: CTerm) -> int:
    F_tok, X_tok = CComb("#F"), CComb("#X")
    cur = CAppC(CAppC(t, F_tok), X_tok)
    n = 0
    while True:
        cur, _ = reduce_d2_whnf(cur)
        if cur == X_tok:
            return n
        if isinstance(cur, CAppC) and cur.fn == F_tok:
            n += 1
            cur = cur.arg
            continue
        raise RuntimeError(f"Not a Church numeral: {cur}")
