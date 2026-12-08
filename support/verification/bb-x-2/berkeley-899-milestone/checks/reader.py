"""Compile the closed packet reader to the literal stripped Polish word."""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from functools import cache, lru_cache


@dataclass(frozen=True)
class CTerm: pass


@dataclass(frozen=True)
class CComb(CTerm): name: str


@dataclass(frozen=True)
class CVarC(CTerm): idx: int


@dataclass(frozen=True)
class CAppC(CTerm): fn: CTerm; arg: CTerm


def C(x: CTerm): return ("C", x)


def vr(v): return ("V", v)


def ap(*xs):
    r = xs[0]
    for x in xs[1:]: r = ("A", r, x)
    return r


def lam(v, body): return ("L", v, body)


def Y_fast(f_e): return ap(C(M_c), ap(C(C_S), ap(C(C_K), f_e), C(M_c)))


def d_s1(x: CTerm) -> CTerm: return CAppC(D_C, CAppC(D_C, x))


def d2_polish(t: CTerm) -> str:
    if isinstance(t, CComb): return "0"
    assert isinstance(t, CAppC)
    return "1" + d2_polish(t.fn) + d2_polish(t.arg)


C_S, C_K, C_I, D_C = (CComb(name) for name in ("S","K","I","0"))
M_c = CAppC(CAppC(C_S, C_I), C_I)
K_D = CAppC(D_C, D_C)
KI_D = d_s1(K_D)
I_D = CAppC(KI_D, D_C)
S_D = CAppC(d_s1(CAppC(K_D, D_C)), D_C)
V, A, L = vr, ap, lam
S, K, H = map(C, (C_S, C_K, D_C))
App, Var = CAppC, CVarC
TREE = ("v", ("L", "A"))


@lru_cache(maxsize=None)
def _has(t: CTerm, i: int) -> bool:
    if isinstance(t, CComb): return False
    if isinstance(t, CVarC): return t.idx == i
    return _has(t.fn, i) or _has(t.arg, i)


@lru_cache(maxsize=None)
def _dec(t: CTerm) -> CTerm:
    if isinstance(t, CComb): return t
    if isinstance(t, CVarC): return CVarC(t.idx - 1)
    return CAppC(_dec(t.fn), _dec(t.arg))


def mk_K(x: CTerm) -> CTerm:
    return CAppC(C_K, x)


def mk_S(f: CTerm, g: CTerm) -> CTerm:
    if f == C_K:
        return C_I
    if isinstance(f, CAppC) and f.fn == C_K:
        a = f.arg
        if g == C_I:
            return a
        if isinstance(g, CAppC) and g.fn == C_K:
            return CAppC(C_K, CAppC(a, g.arg))
        if isinstance(a, CAppC) and a.fn == C_K:
            return a
    return CAppC(CAppC(C_S, f), g)


@lru_cache(maxsize=None)
def d2_cost(t: CTerm) -> int:
    if isinstance(t, CComb):
        return {"S": 11, "K": 3, "I": 9, "KI": 7, "0": 1}[t.name]
    if isinstance(t, CVarC):
        return 1
    assert isinstance(t, CAppC)
    if t == CAppC(C_K, C_I) or t == CAppC(C_S, C_K):
        return 7
    if t == CAppC(CAppC(C_S, C_K), C_K):
        return 9
    if isinstance(t.fn, CComb) and t.fn.name == "S":
        return 4 + d2_cost(t.arg)
    if isinstance(t.fn, CAppC) and isinstance(t.fn.fn, CComb) and t.fn.fn.name == "S":
        if t.fn.arg == C_K:
            return 9
        return 5 + d2_cost(t.fn.arg) + d2_cost(t.arg)
    return 1 + d2_cost(t.fn) + d2_cost(t.arg)


def sk_to_d2_v3(t: CTerm) -> CTerm:
    if isinstance(t, CComb):
        return {"S": S_D, "K": K_D, "I": I_D, "KI": KI_D, "0": D_C}[t.name]
    if isinstance(t, CVarC): return t
    assert isinstance(t, CAppC)
    if t == CAppC(C_K, C_I) or t == CAppC(C_S, C_K): return KI_D
    if t == CAppC(CAppC(C_S, C_K), C_K): return I_D
    if isinstance(t.fn, CComb) and t.fn.name == "S":
        return d_s1(sk_to_d2_v3(t.arg))
    if isinstance(t.fn, CAppC) and isinstance(t.fn.fn, CComb) and t.fn.fn.name == "S":
        if t.fn.arg == C_K: return I_D
        return CAppC(d_s1(sk_to_d2_v3(t.fn.arg)), sk_to_d2_v3(t.arg))
    return CAppC(sk_to_d2_v3(t.fn), sk_to_d2_v3(t.arg))


@cache
def abstract(body):
    """Bracket abstraction in SKI. H is opaque throughout this stage."""
    if not _has(body, 0):
        return mk_K(_dec(body))
    if body == Var(0):
        return C_I
    fn, arg = body.fn, body.arg
    fixed_fn = not _has(fn, 0)
    if fixed_fn and arg == Var(0):
        return _dec(fn)

    candidates = [mk_S(abstract(fn), abstract(arg))]

    def compose(f, g):
        return mk_S(mk_K(f), g)

    if fixed_fn and isinstance(arg, App) and not _has(arg.fn, 0):
        fg = compose(_dec(fn), _dec(arg.fn))
        candidates.append(fg if arg.arg == Var(0) else compose(fg, abstract(arg.arg)))
    if not _has(arg, 0) and isinstance(fn, App) and not _has(fn.fn, 0):
        fc = mk_S(_dec(fn.fn), mk_K(_dec(arg)))
        candidates.append(fc if fn.arg == Var(0) else compose(fc, abstract(fn.arg)))
    return min(candidates, key=d2_cost)


def compile_named(term, env=()):
    tag = term[0]
    if tag == "C":
        return term[1]
    if tag == "V":
        return Var(env.index(term[1]))
    if tag == "A":
        return App(compile_named(term[1], env), compile_named(term[2], env))
    if tag == "L":
        return abstract(compile_named(term[2], (term[1],) + env))
    raise ValueError(tag)


def share_closed(root):
    """Factor equal SK subtrees via ([x]context) subtree before Delta lowering."""
    for _ in range(25):
        counts = Counter()

        def count(tree):
            counts[tree] += 1
            if isinstance(tree, App):
                count(tree.fn)
                count(tree.arg)
        count(root)
        repeated = [t for t in counts if counts[t] > 1 and d2_cost(t) >= 6]
        repeated.sort(key=lambda t: (counts[t] - 1) * d2_cost(t), reverse=True)
        best_gain, best = 0, root
        for shared in repeated[:40]:
            def visit(tree):
                if tree == shared:
                    return 1, Var(0), 0, tree
                if not isinstance(tree, App):
                    return 0, tree, 0, tree
                nl, left, gl, best_left = visit(tree.fn)
                nr, right, gr, best_right = visit(tree.arg)
                occurrences = nl + nr
                replaced = App(left, right) if occurrences else tree
                if gl >= gr:
                    gain, best_here = gl, App(best_left, tree.arg) if gl else tree
                else:
                    gain, best_here = gr, App(tree.fn, best_right)
                if nl and nr:
                    candidate_tree = App(abstract(replaced), shared)
                    improvement = d2_cost(tree) - d2_cost(candidate_tree)
                    if improvement > gain:
                        gain, best_here = improvement, candidate_tree
                return occurrences, replaced, gain, best_here

            _, _, gain, updated = visit(root)
            if gain > best_gain:
                best_gain, best = gain, updated
        if not best_gain:
            return root
        root = best
    return root


def codebook(tree):
    def visit(node, prefix):
        if isinstance(node, str):
            yield node, prefix
        else:
            yield from visit(node[0], prefix + "0")
            yield from visit(node[1], prefix + "1")
    return dict(visit(tree, ""))


def reader_ir(zero, succ, abstraction, application, done, tree=TREE):
    """Construct the single CPS parser shared by denotation and syntax checks."""
    continuation, reader, mapped = map(V, ("k", "r", "rk"))

    def decision(left, right):
        return L("t", A(V("t"), left, right))

    var_prefix = codebook(tree)["v"]
    synthetic_tag = [K if bit == "0" else A(S, K) for bit in var_prefix]

    def dispatch(node):
        if not isinstance(node, str):
            return decision(dispatch(node[0]), dispatch(node[1]))
        if node == "L":
            return A(mapped, abstraction)
        if node == "A":
            return A(reader, L("f", A(mapped, A(application, V("f")))))
        if node != "v":
            raise ValueError(node)
        add_two = L("g", A(succ, A(succ, V("g"))))
        again = A(mapped, add_two, *synthetic_tag)
        finish = decision(A(continuation, zero), A(continuation, A(succ, zero)))
        return decision(finish, again)

    map_child = L("g", A(reader, A(S, A(K, continuation), V("g"))))
    body = L("r", L("k", A(L("rk", dispatch(tree)), map_child)))
    return A(Y_fast(body), done)


def compiled_reader(tree=TREE):
    zero = L("e", A(V("e"), K))
    succ = L("a", L("e", A(V("e"), A(K, V("a")))))
    cons = L("f", A(V("f"), V("x"), V("e")))
    abstraction = L("b", L("e", L("x", A(V("b"), cons))))
    done = L("f", A(V("f"), H, H))
    primitives = [C(compile_named(term)) for term in (zero, succ, abstraction)]
    return share_closed(compile_named(reader_ir(*primitives, S, done, tree)))


def interpreter(tree=TREE):
    lowered = sk_to_d2_v3(compiled_reader(tree))
    return d2_polish(lowered).lstrip("1")
