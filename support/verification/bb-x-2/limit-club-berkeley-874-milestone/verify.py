#!/usr/bin/env python3
# maxilism | CC BY 4.0
"""Verify the sealed 874-state limit club Berkeley table offline, optionally replaying from the blank tape."""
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
    assert all(len(row) == 2 for row in rows) and len(rows) == 874
    assert all(
        type(w) is int and w in (0, 1) and d in ("L", "R") and (t == "Z" or type(t) is int and 0 <= t < 874)
        for row in rows
        for w, d, t in row
    )
    table_hash = digest(json.dumps(rows, separators=(",", ":")))
    assert table_hash == "773a97554c03de157c19afd1603b0f45e329eb64854e280bf092e46b1decb23f"
    assert rows == assemble(g, recipe, model)
    assert rows[0][0] == [1, 'R', 820]
    writer_halts = [arm for row in rows[:823] for arm in row if arm[2] == "Z"]
    assert writer_halts == [[0, "R", "Z"]] * 34
    assert [(q, b) for q in range(823, 874) for b, arm in enumerate(rows[q]) if arm[2] == "Z"] == [(857, 0)]
    assert [(q, b, t) for q, r in enumerate(rows[:823]) for b, (_, _, t) in enumerate(r) if t != "Z" and t >= 823] == [(799, 1, 829)]
    assert all(t == "Z" or t >= 823 for row in rows[823:] for _, _, t in row)
    assert rows[864][0] == [0, "R", 829]
    assert digest(json.dumps(model["full_table"], separators=(",", ":"))) == "480cbad7cb4770cae7b6c1db4e6173709ff42e68e3869f4092d6f0cae1c7b26a"
    check_receiver(rows, 823, model)
    print(f"874-state table rebuilt from 856 named writer controls and 51 receiver states. SHA-256 {table_hash}.", flush=True)

    ref = text("source/reference.blc")
    opt = text("source/optimized.blc")
    check_axiom(ref, opt)
    tree = decode(opt)
    payload = encode(tree, True)
    assert encode(tree) == opt and len(opt) == 7759 and len(payload) == 6584
    assert digest(payload) == "cebc3a46ed9226f5508abc578ad58604106ba455504a89cecbccbaaa430ac15d"
    assert g["terminal_0"] == BIT_WORDS[0] and g["terminal_1"] == BIT_WORDS[1]
    assert payload == g["payload_prefix"] + "".join(g["payload_chunks"]) + g["payload_tail"]
    r = interpreter()
    assert r == model["reader"] and digest(r) == "acc9dffd6c257c4480925cbcc8b452737fbadd8a0458a78fc6f9545f0f7ea2ff"
    assert "11" + r == "".join(g["reader_chunks"])
    word = "11" + r + "".join(BIT_WORDS[int(b)] for b in payload)
    assert digest(word) == "37b20a4998c556abf8c7204f070939485678f9ee2eba4789d6159e63e2a7e594"
    probe = debruijn(named("(lam w (lam n (lam h n)))"))
    projected = ("a", ("l", ("a", ("a", ("v", 0), probe), tree[1][1][2])), tree[2])
    first, cost = observe(r, payload, encode(projected, True))
    receipt = read("evidence/bound.json")
    pts = read("evidence/returns.json")
    assert len(pts) == 133 and (first, cost) == (746272, 547)
    assert receipt["table_sha256"] == table_hash and receipt["states"] == 874 and receipt["entry"] == 829
    for i, (pt, tape) in enumerate(zip(pts, expected(word))):
        assert pt["checkpoint"] == i and pt["state"] == 829 and pt["cells"] == len(tape) and pt["ones"] == tape.count("1")
        assert digest(tape) == pt["physical_sha256"]
        assert type(pt["moves"]) is int and type(pt["head"]) is int and pt["moves"] > (pts[i - 1]["moves"] if i else 0)
    assert receipt["paired_cells"] == pts[0]["cells"] and receipt["canonical_prefix_returns"] == len(pts) - 1
    assert pts[0]["head"] == receipt["handoff_head"] == 13170 and pts[-1]["head"] == -187786
    assert pts[0]["moves"] == receipt["handoff_steps"] == 10694627792
    assert pts[-1]["moves"] == receipt["prefix_moves_from_blank"] == 28472355370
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
    print(f"Conditional bound: BB(874) >= {constant:,} + 547(N_A + 1).", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="check the table, axiom, BLC equivalence, observer, and all mathematical tape receipts (default)")
    mode.add_argument("--full", action="store_true", help="also compile and execute the literal blank-tape replay including all checkpoints")
    args = parser.parse_args()
    verify(args.full)
