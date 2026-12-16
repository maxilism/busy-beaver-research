"""Finite checks used in the Loader comparison."""
from functools import cache
import coc_kernel as c

S, B = c.C_STAR, c.C_BOX
P = lambda a, b: ('P', a, b)
L = lambda a, b: ('L', a, b)
A = lambda f, x: ('A', f, x)
V = lambda n: ('V', n)

def height(t):
    return 1 if len(t) == 2 else 1 + max(height(t[1]), height(t[2]))

def node_count(t):
    if t[0] == "V":
        return 1 + t[1]
    return 1 if t[0] == "S" else 1 + node_count(t[1]) + node_count(t[2])

# Apply the right-shift-before-test rule from Loader's MAYBE. Simulate only
# the most recent record and the number of records that were appended.
# The parser only reads the newest record from each recursive subparser.
@cache
def parse(n):
    t, ty, ctx, x = S, B, (), n
    count, app_count = 1, 0

    def bit():
        nonlocal x
        x //= 2
        return x & 1

    while True:
        if x:
            count += parse(x - 1)[4]
        if not bit():
            return t, ty, ctx, x, count, app_count
        u, ut, uc, residual, extra, _ = parse(x)
        count += extra
        x = residual
        if ctx == uc:
            if ty[0] == 'P' and ty[1] == ut and bit():
                t = c.c_hsub(lambda j: V(j), A(t, u))
                ty = c.c_hsub(lambda j: u if j == 0 else V(j - 1), ty[2])
                app_count += 1
            weaken_choice = bit()
            if ut in (S, B) and weaken_choice:
                ctx = (u,) + ctx
                t, ty = c.c_shift(t, 1), c.c_shift(ty, 1)
        if ctx and bit():
            lam_choice = bit()
            domain, ctx = ctx[0], ctx[1:]
            if ty not in (S, B) or lam_choice:
                t, ty = L(domain, t), P(domain, ty)
            else:
                t = P(domain, t)
        start_choice = bit()
        if ty in (S, B) and start_choice:
            ctx, ty, t = (t,) + ctx, c.c_shift(t, 1), V(0)

def nat_terms():
    nat = P(S, P(P(V(0), V(1)), P(V(1), V(2))))
    def numeral(n):
        body = V(0)
        for _ in range(n):
            body = A(V(1), body)
        return L(S, L(P(V(0), V(1)), L(V(1), body)))
    one = numeral(1)
    # λn X f x. n X f (n X f x).
    side = A(A(V(3), V(2)), V(1))
    double = L(nat, L(S, L(P(V(0), V(1)), L(V(1), A(side, A(side, V(0)))))))
    # λn. n Nat double one, then λh. h Nat exp2 one.
    def iterate(op):
        return L(nat, A(A(A(V(0), nat), op), one))
    exp2 = iterate(double)
    tower = iterate(exp2)
    for f in (double, exp2, tower):
        assert c.coc_pts_infer((), f) == P(nat, nat)
        assert c.c_nf(f) == f
    assert c.coc_pts_infer((), one) == nat
    assert c.c_nf(A(exp2, numeral(2))) == numeral(4)
    assert c.c_nf(A(tower, numeral(3))) == numeral(16)
    for name, t in [('one',one), ('double',double), ('exp2',exp2), ('tower',tower)]:
        print(name, 'normal constructor height', height(t))
    return max(map(height, [one, double, exp2, tower]))

def main():
    seed, hmax = 99, 0
    for n in range(seed+1):
        t, ty, ctx, r, _, _ = parse(n)
        hmax = max(hmax, node_count(t)+node_count(ty)+sum(node_count(d) for d in ctx))
        assert r <= n
    assert parse(58)[:3] == (L(S,S), P(S,B), ())
    print('seed', seed, 'recursive emissions', parse(seed)[4], 'max judgment syntax nodes', hmax)
    assert (parse(seed)[4], hmax) == (30418, 7)
    print('successful applications in individual records', sum(parse(i)[5] for i in range(100)))
    h = nat_terms()
    # D1 reports delta(4)=5304. A small exact lower bound at depth four
    # suffices, so compute it here rather than depending on another audit.
    d4 = sum(c.ast_leaves(t) for t, _ in c.coc_derive(4, []))
    d2 = sum(c.ast_leaves(t) for t, _ in c.coc_derive(2, []))
    print('delta(2), delta(4)', d2, d4)
    assert (d2, d4, h) == (7, 5304, 15)
    assert 2 ** (d4-h-1) > 2*parse(seed)[4] + 5*hmax+seed+16

if __name__ == '__main__':
    main()
