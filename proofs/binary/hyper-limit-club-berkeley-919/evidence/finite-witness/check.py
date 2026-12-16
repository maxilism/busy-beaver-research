# maxilism | CC BY 4.0
"""Verify the explicit closed Hilbert DAG, admission stages and two labelled branches."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import kernel as k


def one_step_target():
    def dp(p, body):
        pair = k.Ex(k.And(k.f_upair(0, 2, 1), k.f_upair(p + 3, 2, 0)))
        return k.Ex(k.Ex(k.And(pair, body)))

    def dt(p, body):
        return dp(p, dp(0, body))

    start = k.Ex(k.And(k.In(0, 1), dt(0, k.And(k.f_zero(3), k.f_zero(1)))))
    closure = k.All(k.Imp(k.In(0, 1), dt(0, k.Neg(k.BOT))))
    return k.Ex(k.And(start, closure))


def schema(op, x):
    if op == "AxK":
        a, b = x
        return k.Imp(a, k.Imp(b, a))
    if op == "AxS":
        a, b, c = x
        return k.Imp(k.Imp(a, k.Imp(b, c)), k.Imp(k.Imp(a, b), k.Imp(a, c)))
    if op == "AxDN":
        (a,) = x
        return k.Imp(k.Neg(k.Neg(a)), a)
    if op == "AxDist":
        a, b = x
        return k.Imp(k.All(k.Imp(a, b)), k.Imp(k.All(a), k.All(b)))
    if op == "AxVac":
        (a,) = x
        return k.Imp(a, k.All(k.shift1(a)))
    if op == "GlazerG":
        (a,) = x
        return k.ax_glazer_g(a)
    raise ValueError(f"unknown axiom {op}")


def packet_formula():
    s = (HERE.parents[1] / "source" / "axiom" / "axiom.ast").read_text().strip()
    assert hashlib.sha256(s.encode("ascii")).hexdigest() == "7e4acdce1dcb8c21fe3d52e721da6c43608e19ab0c6d9993ed7334ee0c45213e"
    i = 0

    def read():
        nonlocal i
        tag = s[i]
        i += 1
        if tag == "b":
            return k.BOT
        if tag == "a":
            return k.All(read())
        if tag == "i":
            return k.Imp(read(), read())
        assert tag == "m"
        j = s.index(";", i)
        x, y = map(int, s[i:j].split(","))
        i = j + 1
        assert min(x, y) >= 0
        return k.In(x, y)

    f = read()
    assert i == len(s) and not k.free_vars(f)
    return f


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions check the certificate.")
    archive = (HERE / "proof.json.gz").read_bytes()
    assert hashlib.sha256(archive).hexdigest() == "d087019c675fcf5dcd5e39749e0a808da306dae73df9ac0956a3d92964c137b6"
    cert = json.loads(gzip.decompress(archive))
    formulas = []
    heights = []
    is_nat = lambda x: type(x) is int and x >= 0
    for row in cert["formulas"]:
        op, *a = row
        if op == "b":
            assert not a
            f = k.BOT
            h = 0
        elif op == "m":
            i, j = a
            assert is_nat(i) and is_nat(j)
            f = k.In(i, j)
            h = 1 + max(i, j)
        else:
            assert all(is_nat(v) and v < len(formulas) for v in a)
            if op == "a":
                (i,) = a
                f = k.All(formulas[i])
                h = 1 + heights[i]
            else:
                assert op == "i"
                i, j = a
                f = k.Imp(formulas[i], formulas[j])
                h = 1 + max(heights[i], heights[j])
        formulas.append(f)
        heights.append(h)
    derivations = []

    def mp(p, q):
        f, fi = p
        a, ai = q
        assert isinstance(f, k.Imp) and f.a == a
        return f.b, 1 + max(fi, ai)

    def carry(p):
        return p[0], p[1] + 1

    def generalize(p):
        return k.All(p[0]), p[1] + 1

    for row in cert["steps"]:
        op, *args = row
        assert all(is_nat(i) for i in args)
        if op in ("MP", "Gen"):
            parents = [derivations[i] for i in args]
            out = mp(*parents) if op == "MP" else generalize(*parents)
        elif op == "ExtCong":
            assert not args
            out = k.AX_EXT_CONG, 3
        elif op == "AxUI":
            i, n = args
            a = formulas[i]
            out = k.Imp(k.All(a), k.subst0(n, a)), 1 + max(heights[i], n)
        else:
            f = schema(op, [formulas[i] for i in args])
            n = 1 + max(heights[i] for i in args)
            out = f, n + (2 if op == "GlazerG" else 0)
        derivations.append(out)
    H = one_step_target()
    h = derivations[-1]
    target_index = cert["target"]
    assert len(derivations) == 19521 and len(formulas) == 6866
    assert is_nat(target_index) and cert["original_dag_nodes"] == 6107 and h == (H, 154) and formulas[target_index] == H
    assert heights[target_index] == 54 and not k.free_vars(H)
    A = packet_formula()

    def height(f):
        if isinstance(f, k.Bot):
            return 0
        if isinstance(f, k.In):
            return 1 + max(f.i, f.j)
        if isinstance(f, k.All):
            return 1 + height(f.body)
        return 1 + max(height(f.a), height(f.b))

    assert height(A) == 125
    H_H = mp((schema("AxK", [H, H]), 55), h)
    assert H_H == (k.Imp(H, H), 155)
    ordinary = carry(carry(h))
    doubled = mp(H_H, carry(h))
    assert ordinary == doubled == (H, 156)
    H_A = mp((schema("AxK", [H, A]), 126), h)
    labelled = mp(H_A, (A, 0))
    assert H_A == (k.Imp(A, H), 155) and labelled == (H, 156)
    print(f"{len(derivations)} checked replay instructions from the original 6107-node proof, target H(P) at stage 154, h(H)=54, h(A)=125")
    print("K(H,H) at 55 and K(H,A) at 126, H->H and A->H at 155, carry, MP, and labelled-A MP yield H at 156.")


if __name__ == "__main__":
    main()
