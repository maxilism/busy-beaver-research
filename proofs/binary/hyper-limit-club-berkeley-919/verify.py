#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Verify the sealed 919-state limit HLCB table offline, optionally replaying from the blank tape."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "checks"))
sys.setrecursionlimit(10000)
from assembler import assemble
from bound import check as check_bound
from observer import BIT_WORDS, check as observe
from physical import expected, run
from reader_base import check_receiver, decode, encode, interpreter, debruijn, named

sys.path.insert(0, str(ROOT / "source" / "axiom"))
from check import check as check_axiom


def digest(value):
    return hashlib.sha256(value.encode("ascii")).hexdigest()


def read(name):
    raw = (ROOT / name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith(".gz") else raw)


def text(name):
    return (ROOT / name).read_text(encoding="ascii").strip()


def verify(full):
    if not __debug__:
        raise RuntimeError("Use the ordinary Python interpreter with assertions enabled.")
    rows = read("data/table.json.gz")
    g = read("data/grammar.json.gz")
    recipe = read("data/writer.json.gz")
    model = read("data/receiver.json")
    assert all(len(row) == 2 for row in rows) and len(rows) == 919
    assert all(
        type(w) is int and w in (0, 1) and d in ("L", "R") and (t == "Z" or type(t) is int and 0 <= t < 919)
        for row in rows
        for w, d, t in row
    )
    table_hash = digest(json.dumps(rows, separators=(",", ":")))
    assert table_hash == "a91a9818c2306c18514358f5be0c600530a4a31f70c657215dcad88cd5712d11"
    assert rows == assemble(g, recipe, model)
    assert rows[0][0] == [1, 'R', 865]
    writer_halts = [arm for row in rows[:868] for arm in row if arm[2] == "Z"]
    assert writer_halts == [[0, "R", "Z"]] * 39
    assert [(q, b) for q in range(868, 919) for b, arm in enumerate(rows[q]) if arm[2] == "Z"] == [(902, 0)]
    assert [(q, b, t) for q, r in enumerate(rows[:868]) for b, (_, _, t) in enumerate(r) if t != "Z" and t >= 868] == [(845, 1, 874)]
    assert all(t == "Z" or t >= 868 for row in rows[868:] for _, _, t in row)
    assert rows[909][0] == [0, "R", 874]
    assert digest(json.dumps(model["full_table"], separators=(",", ":"))) == "480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a"
    check_receiver(rows, 868, model)
    print(f"919-state table rebuilt from 904 named writer controls and 51 receiver states. SHA-256 {table_hash}.", flush=True)

    ref = text("source/reference.blc")
    opt = text("source/optimized.blc")
    check_axiom(ref, opt)
    tree = decode(opt)
    payload = encode(tree, True)
    assert encode(tree) == opt and len(opt) == 8349 and len(payload) == 7028
    assert digest(payload) == "dc561fb1cea3c5a897a9e7f5f01c8a1960029ec7fee2ff2b222dad2d25496d01"
    assert g["terminal_0"] == BIT_WORDS[0] and g["terminal_1"] == BIT_WORDS[1]
    assert payload == g["payload_prefix"] + "".join(g["payload_chunks"]) + g["payload_tail"]
    r = interpreter()
    assert r == model["reader"] and digest(r) == "acc9dffd6c257c4480925cbcc8b452737fbadd8a0458a78fc6f9545f0f7ea2ff"
    assert "11" + r == "".join(g["reader_chunks"])
    word = "11" + r + "".join(BIT_WORDS[int(b)] for b in payload)
    assert digest(word) == "2e02f5a987a3b0a98bbbabb1c357f3aee38bc037094c5a20e15d724136208ab2"
    probe = debruijn(named("(lam w (lam n (lam h n)))"))
    projected = ("a", ("l", ("a", ("a", ("v", 0), probe), tree[1][1][2])), tree[2])
    first, cost = observe(r, payload, encode(projected, True))
    receipt = read("evidence/bound.json")
    pts = read("evidence/returns.json")
    assert len(pts) == 133 and (first, cost) == (822597, 547)
    assert receipt["table_sha256"] == table_hash and receipt["states"] == 919 and receipt["entry"] == 874
    for i, (pt, tape) in enumerate(zip(pts, expected(word))):
        assert pt["checkpoint"] == i and pt["state"] == 874 and pt["cells"] == len(tape) and pt["ones"] == tape.count("1")
        assert digest(tape) == pt["physical_sha256"]
        assert type(pt["moves"]) is int and type(pt["head"]) is int and pt["moves"] > (pts[i - 1]["moves"] if i else 0)
    assert receipt["paired_cells"] == pts[0]["cells"] and receipt["canonical_prefix_returns"] == len(pts) - 1
    assert pts[0]["head"] == receipt["handoff_head"] == 14058 and pts[-1]["head"] == -186898
    assert pts[0]["moves"] == receipt["handoff_steps"] == 12397603842
    assert pts[-1]["moves"] == receipt["prefix_moves_from_blank"] == 31181966876
    prefix = pts[-1]["moves"] - pts[0]["moves"]
    assert prefix == receipt["prefix_moves_from_entry"] and (receipt["full_returns_before_walk"], receipt["cost_per_demand"]) == (first, cost)
    constant = check_bound(pts[0]["moves"], prefix, first, cost)
    assert constant == receipt["lower_bound_constant"]
    if full:
        print("Replaying the complete two-symbol table from blank through 132 returns.", flush=True)
        actual = run(rows, word)
        assert actual == pts
        print(f"133 complete physical tape, blank-exterior, state, head and time comparisons passed. Final move {actual[-1]['moves']:,}.", flush=True)
    else:
        print("Checked the stored receipts against 133 independently derived mathematical tape images. Use --full to replay the physical machine.", flush=True)
    print(f"Conditional bound: BB(919) >= {constant:,} + 547(N_A + 1).", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="check the table, axiom, BLC equivalence, observer, and all mathematical tape receipts (default)")
    mode.add_argument("--full", action="store_true", help="also compile and execute the literal blank-tape replay including all checkpoints")
    args = parser.parse_args()
    verify(args.full)
