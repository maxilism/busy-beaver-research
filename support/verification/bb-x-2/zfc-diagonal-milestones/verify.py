"""Rebuild each reader input and check whole-tape checkpoints and the observer."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from conversion import Conversion
from reader import interpreter
from observer import BIT_WORDS, check as check_observer

TABLE_HASHES = {
    661: "e70f595dc82530b296828eef16b260c66553f48e556be76c8aa53fc036a8a554",
    663: "614b16f5dee81508bf88130f8a5c9c22e0a13e5fbfda022b71af8b2957ceff0a",
}


def digest(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def named(expression):
    tokens = iter(re.findall(r"[()]|[^\s()]+", expression))
    def parse(token):
        if token != "(":
            assert token != ")"
            return token
        tag = next(tokens)
        if tag == "lam":
            var = next(tokens)
            result = ("l", var, parse(next(tokens)))
            assert next(tokens) == ")"
            return result
        result = parse(tag)
        for token in tokens:
            if token == ")":
                return result
            result = ("a", result, parse(token))
        raise ValueError("Unclosed application")
    tree = parse(next(tokens))
    assert next(tokens, None) is None
    return tree


def debruijn(node, env=()):
    if isinstance(node, str):
        return ("v", env.index(node))
    if node[0] == "l":
        return ("l", debruijn(node[2], (node[1],) + env))
    return ("a", debruijn(node[1], env), debruijn(node[2], env))


def decode(bits):
    pos = 0
    def parse(depth):
        nonlocal pos
        if bits[pos] == "1":
            end = bits.index("0", pos)
            index = end - pos - 1
            assert 0 <= index < depth
            pos = end + 1
            return ("v", index)
        tag = bits[pos:pos+2]
        pos += 2
        if tag == "00":
            return ("l", parse(depth+1))
        assert tag == "01"
        return ("a", parse(depth), parse(depth))
    tree = parse(0)
    assert pos == len(bits)
    return tree


def encode(tree, packet=False):
    tag = tree[0]
    if tag == "v":
        n = tree[1]
        if packet:
            return "0" + "1"*(n//2) + "0" + str(n%2)
        return "1"*(n+1) + "0"
    if tag == "l":
        return ("10" if packet else "00") + encode(tree[1], packet)
    return ("11" if packet else "01") + encode(tree[1], packet) + encode(tree[2], packet)


def check_source(machine, model):
    definitions = dict((name, named(expr)) for name,expr in
                       (line.split(" = ", 1) for line in (HERE/"worker.lam").read_text().splitlines() if line))
    count = definitions["count"+str(machine["states"])]
    numeral = ("a", ("a", count, "D"), definitions["zero"])
    for var in reversed(("Y","eq","gN","g2","e2","D")):
        numeral = ("a", ("l", var, numeral), definitions[var])
    bits = machine["blc_source"]
    assert digest(bits) == machine["source_sha256"]
    term = decode(bits)
    assert encode(term) == bits
    y = debruijn(definitions["Y"])
    assert term[0] == "a" and term[1][0] == "l" and term[2] == y
    body = term[1][1]
    walk = debruijn(named("(lam w (lam n (n w (lam x x))))"))
    assert body[:2] == ("a", ("a", ("v",0), walk))
    emitted_numeral = ("a", ("l",body[2]), y)
    opaque = [encode(y), encode(debruijn(count))]
    assert Conversion().equal(encode(debruijn(numeral)), encode(emitted_numeral), opaque)
    projection = debruijn(named("(lam w (lam n (lam h n)))"))
    projected = ("a", ("l", ("a", ("a", ("v",0), projection), body[2])), y)
    packet = encode(term, True)
    assert digest(packet) == machine["packet_sha256"]
    first_walk, cost = check_observer(model["reader"], packet, encode(projected, True))
    assert first_walk == machine["first_walk"] and cost == 547
    word = "11" + model["reader"] + "".join(BIT_WORDS[int(ch)] for ch in packet)
    assert digest(cells(word)) == machine["handoff_sha256"]
    return word


def check_receiver(table, off, model):
    mapping = list(range(off,len(table)))
    assert len(mapping) == len(model["full_table"]) == 51
    for i,row in enumerate(model["full_table"]):
        for b,(w,d,q) in enumerate(row):
            assert table[off+i][b] == [w,d,"Z" if q=="Z" else off+q]
    ports, code = model["ports"], model["code_map"]
    costs = {}
    for window in model["windows"]:
        pair = list(map(int,code[window["tape"]]))
        h = int(window["entry"] == "right")
        q = off + ports[window["start"]]
        for moves in range(1,window["within"]+1):
            w,d,q = table[q][pair[h]]
            pair[h] = w
            h += 1 if d=="R" else -1
            if q=="Z" or h not in (0,1):
                break
        else:
            raise AssertionError(window)
        assert pair == list(map(int,code[window["writes"]]))
        if window["out"] == "halt":
            assert q == "Z"
        else:
            assert h == (2 if window["out"]=="right" else -1)
            assert q == off+ports[window["end"]]
        costs[window["start"],window["tape"]] = moves
    assert len(costs) == 70
    assert [costs[k] for k in [("D0:0","1"),("D1:0","1"),("D1:0","2"),("REW:1","0")]] == [2,2,4,3]


def cells(word):
    return "".join("1"+symbol for symbol in word)


def take(word):
    slots = 1
    for end, char in enumerate(word, 1):
        slots += 1 if char == "1" else -1
        if slots == 0:
            return word[:end], word[end:]
    raise ValueError("Incomplete tree")


def contract(word):
    word = word.lstrip("1")
    if word.startswith("00"):
        a, rest = take(word[2:])
        _, rest = take(rest)
        return a + rest
    assert word.startswith("010")
    a, rest = take(word[3:])
    b, rest = take(rest)
    c, rest = take(rest)
    return a + c + "1" + b + c + rest


def check_machine(binary, machine, model):
    n,off,rows = machine["states"],machine["boot_states"],machine["full_table"]
    assert n == len(rows) == off+51
    assert TABLE_HASHES[n] == machine["table_sha256"] == digest(json.dumps(rows,separators=(",",":")))
    assert rows[0][0] == {661:[1,"R",303],663:[0,"R",541]}[n]
    assert sum(arm[2]=="Z" for row in rows for arm in row)==1
    assert all(len(row)==2 and all(w in (0,1) and d in ("L","R") and
               (q=="Z" or isinstance(q,int) and 0<=q<n) for w,d,q in row) for row in rows)
    entry = off+6
    crossings = [(i,arm) for i,row in enumerate(rows[:off]) for arm in row if arm[2] in range(off,n)]
    assert len(crossings)==1 and crossings[0][1]==[0,"R",entry]
    assert rows[off+41][0] == [0,"R",entry]
    check_receiver(rows,off,model)
    word = check_source(machine,model)
    lines = [f"{n} {entry} {crossings[0][0]} {off+41} 0 133"]
    for row in rows:
        for w,d,q in row:
            lines.append(f"{w} {1 if d=='R' else -1} {-1 if q=='Z' else q}")
    lines.append("0")
    for index in range(133):
        tape = cells(word)
        lines.extend((str(len(tape)),tape))
        if index<132:
            word = contract(word)
    output=subprocess.check_output([binary],input="\n".join(lines)+"\n",text=True)
    checkpoints=[list(map(int,line.split())) for line in output.splitlines()]
    assert len(checkpoints)==133 and all(row[0]==i and row[2]==entry for i,row in enumerate(checkpoints))
    assert [checkpoints[0],checkpoints[-1]]==machine["checkpoints"]
    print(f"{n} states, {checkpoints[0][1]:,} moves to handoff, {checkpoints[-1][1]:,} moves to return 132",flush=True)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    machines = json.loads((HERE/"champions.json").read_bytes())
    receiver = json.loads((HERE/"receiver.json").read_bytes())
    assert [m["states"] for m in machines]==[661,663]
    assert digest(receiver["reader"])=="acc9dffd6c257c4480925cbcc8b452737fbadd8a0458a78fc6f9545f0f7ea2ff"
    assert interpreter() == receiver["reader"]
    for m in machines:
        check_machine(Path(sys.argv[1]).resolve(),m,receiver)
