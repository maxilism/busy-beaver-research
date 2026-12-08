"""Reproduce the nine closed witnesses from the published source and local beta joins."""
import hashlib
import os
import subprocess
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from terms import contract, encode, lower, named, normal, occurrences, parse_bits, replace, rewrite, sexpr

PINS = {
    "coc-1490": "8e7b8f81b56242d0eafded3e5d73a05b2484c57c37ea2b6e408ff51f052d11d6",
    "coc-1494": "1abe084ca737a9c6512781e0e10e598d56e09089de21e201ec7370aeedde4981",
    "coc-1506": "aac34c23864ce9c9251e795967c623738e523062ba6f24113881bd2c82e2427c",
    "coc-1510": "623fc091b48600e6c68fcd756e60189861311ad11967ad8bb6d191c6df64b079",
    "zfc-4911": "fd5def21ea54d7c3ac625b3ddd11879e6f707a52f2abefa6aa5461fd22658d6f",
    "zfc-4927": "99c48bc99d4da90ea43d77944ec3a1b62cb8109e9f6d810d710d674bf9e79fdb",
    "zfc-4975": "db9144491df8ca4ff29f0f9364a824fe00a0d8138f59bbf41a6115a91510cf88",
    "zfc-4991": "7243e6c293e4625aa7cbb627784686d8f668f44c10d2244b41da936c20e0be3d",
    "zfc-coc-6455": "a62e02a009dd50f1981de554e468c1add8a099c90ce0554ed77c11a622ce9970",
}
SEED_PINS = {
    661: "310436ffd28e3bae07c64802731e11d1ff893fd29c112731e7c8a18f718946b1",
    663: "d454f0c26ff5313c2cc5bfe549acc561242f6ae15b3316c42aea2536ca005257",
}
ZERO = ("v", 0)
TWO = lower(named(r"\f.\x. f (f x)"))
RANK = lower(named(r"\r.\n. n (\p.\x. x (r p) x) (\x. x x)"))


def sha(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def app(fn, *args):
    for arg in args:
        fn = ("a", fn, arg)
    return fn


def church(n):
    body = ZERO
    for _ in range(n):
        body = app(("v", 1), body)
    return ("l", ("l", body))


def replay(term, records, *, substitute=None):
    for action, path, bits, saving, *joins in records:
        def step(old, depth):
            new = parse_bits(bits, depth)
            if substitute is None:
                assert len(encode(old)) - len(bits) == saving > 0
            else:
                new = replace(new, substitute)
            if action == "reduce":
                assert not joins and contract(old) == new
            elif action == "share":
                assert not joins and contract(new) == old
            else:
                assert action == "join" and len(joins) == 2
                left, right = old, new
                for p in joins[0]:
                    left = rewrite(left, p, lambda node, _: contract(node))
                for p in joins[1]:
                    right = rewrite(right, p, lambda node, _: contract(node))
                assert left == right
            return new
        term = rewrite(term, path, step)
    return term


def witness(name, reconstructed, count):
    bits = (HERE / (name + ".blc")).read_bytes().decode("ascii")
    assert len(bits) == int(name.split("-")[-1]) and sha(bits) == PINS[name]
    assert parse_bits(bits) == reconstructed and encode(reconstructed) == bits
    print(f"{name}  {len(bits)} bits  {count} conversions  {sha(bits)}")


def coc(sources, certificates):
    original = parse_bits(sources["coc_worker"])
    assert len(encode(original)) == 1472
    clock = lower(named(r"let c = \f.\x. f (f x) in c c (\n. n (\x. x x) n) c"))
    boosted = app(clock, original, TWO)
    assert sha(encode(boosted)) == "83a15679b02e3ac22896ef9b768df754a454fe9ef58b2f041798c2dd345c2dad"

    for size, copies in ((1490, 3), (1494, 4), (1506, 7), (1510, None)):
        name = f"coc-{size}"
        if copies is None:
            base = boosted
            records = certificates[name]
        else:
            chain = app(ZERO, *([ZERO] * (copies - 1)))
            base = app(("l", app(chain, original, ZERO)), TWO)
            if size == 1490:
                assert sha(encode(base)) == "45e706ee6e9935991bee9cbe57fc36a583dbc6b85faa17a008a528c829f32dbf"
            records = certificates["coc-1490"]
        assert len(records) == (7 if size == 1510 else 5)
        compact = replay(base, records)
        witness(name, compact, len(records))
        if size == 1494:
            listing = lower(named((HERE / "coc-1494.lam").read_text("ascii")))
            assert encode(listing) == encode(compact)
            if compiler := os.environ.get("BLC"):
                output = subprocess.check_output([compiler, "blc", str(HERE / "coc-1494.lam")])
                if output != encode(listing).encode("ascii"):
                    raise ValueError("Tromp compiler output differs from coc-1494.blc")
                print("Tromp compiler matched all 1,494 bits.")
            worker = compact[1][1][1][2]
            assert len(encode(worker)) == 1454
            assert compact == app(("l", app(chain, worker, ZERO)), TWO)
            for stage, value in enumerate((0, 1, 7, 97)):
                assert normal(app(worker, church(stage))) == church(value)
    return boosted


def zfc(sources, certificates, loader):
    text = sources["zfc_definitions"]
    assert sha(text) == "0ca62e04081caf31a1b1502b3e3a07197121f464d8096a1ef296dfb0b7a3e466"
    definitions = {name: sexpr(expr) for name, expr in
                   (line.split(" = ", 1) for line in text.splitlines() if line)}
    fixed = lower(definitions["Y"])
    walk = lower(named(r"\w.\n. n w (\x. x)"))
    zero = lower(definitions["zero"])
    one = ("l", ("l", app(("v", 1), zero)))
    for states, plain, rank in ((661, "zfc-4911", "zfc-4975"), (663, "zfc-4927", "zfc-4991")):
        bits = sources["zfc_observed"][str(states)]
        assert sha(bits) == SEED_PINS[states]
        observed = parse_bits(bits)
        body = observed[1][1][2]
        assert observed == app(("l", app(ZERO, walk, body)), fixed)
        extracted = app(("l", body), fixed)
        driver = definitions[f"count{states}"]
        source = app(driver, "D", definitions["zero"])
        for var in reversed(("Y", "eq", "gN", "g2", "e2", "D")):
            source = app(("l", var, source), definitions[var])
        source, count = lower(source), lower(driver)
        assert occurrences(extracted, count) == occurrences(source, count) == 1
        assert occurrences(fixed, count) == 0 and occurrences(count, fixed) == 0
        atoms = {count: ("atom", "count"), fixed: ("atom", "Y")}
        assert normal(replace(source, atoms)) == normal(replace(extracted, atoms))
        expected = 32 if states == 661 else 37
        assert len(certificates[plain]) == len(certificates[rank]) == expected
        compact = replay(extracted, certificates[plain])
        witness(plain, compact, expected)
        rank_source = app(("l", app(ZERO, RANK, body, TWO)), fixed)
        witness(rank, replay(rank_source, certificates[rank]), expected)
        if states == 661:
            mapping = {count: app(count, loader)}
            assert occurrences(compact, count) == 1
            joint = replay(replace(extracted, mapping), certificates[plain], substitute=mapping)
            assert joint == replace(compact, mapping)
            witness("zfc-coc-6455", joint, expected)
    for numeral, value in ((zero, 4), (one, 256)):
        assert normal(app(fixed, RANK, numeral, TWO)) == church(value)
    print("Named 1,494-bit source compiles exactly. CoC stages 0 through 3 and rank folds 0 and 1 passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    sys.setrecursionlimit(8000)
    sources = json.loads((HERE / "sources.json").read_text("ascii"))
    certificates = json.loads((HERE / "beta-certificates.json").read_text("ascii"))
    zfc(sources, certificates, coc(sources, certificates))
