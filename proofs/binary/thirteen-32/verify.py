# maxilism | CC BY 4.0

import re
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LABELS = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefgZ"
DIGEST = "b63407e13bbac075c381b5bea43fcaeb54e85d58d9cea77b9aabb71c9d35f348"


def need(ok, message):
    if not ok:
        raise SystemExit("FAILED: " + message)


def source(name):
    return (ROOT / "source" / (name + ".lean")).read_text(encoding="utf-8")


def table():
    data = (ROOT / "Thirteen.tm").read_bytes()
    need(sha256(data).hexdigest() == DIGEST, "unexpected Thirteen.tm bytes")
    rows = data.decode("ascii").rstrip("\n").split("_")
    need(len(rows) == 32 and all(len(row) == 6 for row in rows), "expected 32 rows")
    clauses = ["def physical : Nat → Nat → Option (Nat × Bool × Nat)"]
    rules = []
    for q, row in enumerate(rows):
        for bit in (0, 1):
            w, d, y = row[3*bit:3*bit+3]
            need(w in "01" and d in "LR" and y in LABELS, f"invalid {LABELS[q]}{bit}")
            dest = LABELS.index(y)
            right = "true" if d == "R" else "false"
            clauses.append(f"  | {q}, {bit} => some ({w}, {right}, {dest})")
            rules.append((int(w), 1 if d == "R" else -1, dest))
    clauses.extend(["  | _, _ => none", "end Thirteen"])
    body = source("ThirteenPhysical").partition("namespace Thirteen\n")[2]
    need(body.splitlines() == clauses, "Thirteen.physical mismatch")
    need([i for i, rule in enumerate(rules) if rule[2] == 32] == [7], "halt slot")
    print("All 64 actions agree with Lean. Only D1 enters Z, by 1RZ.")
    return rules


def startup(rules):
    ones = set()
    q = x = 0
    for step in range(1, 2449):
        w, move, q = rules[2*q + (x in ones)]
        need(q < 32, f"early halt at step {step}")
        if w:
            ones.add(x)
        else:
            ones.discard(x)
        x += move

    # Lean lists the left tape nearest first. L scans the final field bit.
    cold = source("ThirteenCold")
    match = re.search(r"^def debris : Band := \[([01](?:,[01]){38})\]\n", cold, re.M)
    need(match, "invalid debris")
    debris = match.group(1).split(",")
    statement = ("def left : Band := 0 :: debris "
                 "theorem startup : Reach physical 2448 (cold 4 121) "
                 "(L 22 ((enc (fields (List.replicate 13 1 ++ [5,1]))).reverse ++ left) O) :=")
    need(statement in " ".join(cold.split()), "Thirteen.startup mismatch")
    fields = "".join("010" + "11"*n for n in [1]*13 + [5, 1])
    tape = "".join(reversed(debris)) + "0" + fields + "11"
    need((q, x) == (22, 118), "wrong state or head position")
    need(ones == {i for i, b in enumerate(tape, start=-4) if b == "1"},
         "wrong tape at startup")
    print(f"After 2448 steps from blank, state W scans cell 118. The full tape agrees ({len(ones)} ones).")


if __name__ == "__main__":
    startup(table())
