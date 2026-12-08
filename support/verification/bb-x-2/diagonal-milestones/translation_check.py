"""Finite checks used in the Loader comparison."""
import coc_kernel as c

S, BOX = c.C_STAR, c.C_BOX
def var(n): return ("V", n)
def pi(a, b): return ("P", a, b)
def lam(a, b): return ("L", a, b)
def app(f, x): return ("A", f, x)
def lift(t): return c.c_shift(t, 1)
def sub(b, u): return c.c_hsub(lambda j: u if j == 0 else var(j - 1), b)


def transitions(bit):
    """Newest Loader record only. DESCEND results affect the discarded accumulator."""
    ctx, t, ty = (), S, BOX
    while bit("loop"):
        uc, u, ut = transitions(bit)
        if ctx == uc:
            if ty[0] == "P" and ty[1] == ut and bit("app"):
                t, ty = c.c_hsub(var, app(t, u)), sub(ty[2], u)
            weak = bit("weak")
            if ut in (S, BOX) and weak:
                ctx, t, ty = (u,) + ctx, lift(t), lift(ty)
        if ctx and bit("abstract"):
            lambda_choice = bit("lambda")
            A, ctx = ctx[0], ctx[1:]
            if ty not in (S, BOX) or lambda_choice:
                t, ty = lam(A, t), pi(A, ty)
            else:
                t = pi(A, t)
        v = bit("var")
        if ty in (S, BOX) and v:
            ctx, t, ty = (t,) + ctx, var(0), lift(t)
    return ctx, t, ty


def parse(n):
    def bit(_):
        nonlocal n
        n >>= 1
        return n & 1
    return transitions(bit)


def emit(actions):
    actions = iter(actions)
    bits = []
    def choose(label):
        expected, flag = next(actions)
        assert label == expected, (label, expected)
        bits.append(flag)
        return flag
    record = transitions(choose)
    assert next(actions, None) is None
    n = sum(b << j for j, b in enumerate(bits, start=1))
    assert parse(n) == record
    return n, record


def check_majorant():
    # Same closed arithmetic terms as accumulator_check.py. Only typecheck
    # the huge majorant. Its numeral is deliberately never materialized.
    nat = pi(S, pi(pi(var(0), var(1)), pi(var(1), var(2))))
    def numeral(n):
        body = var(0)
        for _ in range(n):
            body = app(var(1), body)
        return lam(S, lam(pi(var(0), var(1)), lam(var(1), body)))
    one = numeral(1)
    side = app(app(var(3), var(2)), var(1))
    double = lam(nat, lam(S, lam(pi(var(0), var(1)),
                 lam(var(1), app(side, app(side, var(0)))))))
    def iterate(op):
        return lam(nat, app(app(app(var(0), nat), op), one))
    exp2 = iterate(double)
    tower = iterate(exp2)
    twice = lam(nat, app(tower, app(tower, var(0))))
    def height(term):
        if term[0] in ("S", "V"):
            return 1
        return 1 + max(height(term[1]), height(term[2]))
    assert c.coc_pts_infer((), twice) == pi(nat, nat)
    assert height(tower) == 15
    for b in [0, 1, 8, 32, 64]:
        w = app(exp2, numeral(5*b+8))
        observed = app(app(app(w, nat), twice), w)
        assert height(observed) <= 5*b + 40
        assert c.coc_pts_infer((), observed) == nat
    print("majorant program type and heights checked; fixed tower height", height(tower))

def main():
    check_majorant()
    k = pi(S, S)
    t = lam(k, lam(S, var(1)))
    ty = pi(k, pi(S, k))
    d3 = dict(c.coc_derive(3, []))
    d4 = dict(c.coc_derive(4, []))
    assert d3[t] == ty and ty not in d3 and ty in d4
    assert parse(58) == ((), lam(S, S), pi(S, BOX))
    assert c.coc_pts_infer((), pi(S, S)) == BOX

    leaf = [("loop", 0)]
    begin_var = [("loop", 1)] + leaf + [("weak", 0), ("var", 1)]
    abstract_pi = [("loop", 1)] + leaf + [("abstract", 1), ("lambda", 0)]
    base = begin_var + abstract_pi + [("var", 0)]
    variable = begin_var + abstract_pi + [("var", 1)]
    weakened = base + [("loop", 1)] + base + leaf + [
        ("weak", 1), ("abstract", 0), ("var", 0)]
    one_app = [("loop", 1)] + weakened + leaf + [
        ("app", 1), ("weak", 0), ("abstract", 0), ("var", 0)]
    B = pi(S, var(0))
    n, record = emit(variable + one_app + one_app + leaf)
    term = app(app(var(0), B), B)
    assert record == ((B,), term, B)
    assert c.coc_pts_infer((B,), term) == B
    print("stream 58 and its Pi reification checked")
    print("strict type-recovery counterexample at depths 3 and 4 checked")
    print("genuine dynamic-codomain record", n, "bit length", n.bit_length())
    print(record)

if __name__ == "__main__":
    main()
