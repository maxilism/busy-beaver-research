# maxilism | CC BY 4.0

from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LABELS = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefZ"
DIGEST = "9550f4ec058123858abfeefef69b2f80e456fbaa0f7350efa293de9415b0c9cd"


def need(ok, message):
    if not ok:
        raise SystemExit("FAILED: " + message)


def source(name):
    return (ROOT / "source" / (name + ".lean")).read_text(encoding="utf-8")


def table():
    data = (ROOT / "BudPlus.tm").read_bytes()
    need(sha256(data).hexdigest() == DIGEST, "unexpected BudPlus.tm bytes")
    text = data.decode("ascii").rstrip("\n")
    literal = source("BudLiteral").splitlines()
    need(f'def machineText : String := "{text}"' in literal, "machineText mismatch")
    need(f'  "{LABELS}".toList.getD k \'?\'' in literal, "state labels mismatch")

    # Reconstruct every Lean clause from the released table in state and bit order.
    rows = text.split("_")
    need(len(rows) == 31 and all(len(row) == 6 for row in rows), "expected 31 rows")
    clauses, rules = [], []
    for q, row in enumerate(rows):
        for bit in (0, 1):
            w, d, y = row[3*bit:3*bit+3]
            need(w in "01" and d in "LR" and y in LABELS, f"invalid {LABELS[q]}{bit}")
            dest = LABELS.index(y)
            right = "true" if d == "R" else "false"
            clauses.append(f"  | {q}, {bit} => some ({w}, {right}, {dest})")
            rules.append((int(w), 1 if d == "R" else -1, dest))
    clauses.append("  | _, _ => none")
    header = "def physical : Nat → Nat → Option (Nat × Bool × Nat)\n"
    body = source("BudPhysical").partition(header)[2].partition("\nend Bud")[0]
    need(body.splitlines() == clauses, "Bud.physical mismatch")
    need([i for i, (_, _, y) in enumerate(rules) if y == 31] == [2], "halt slot")
    print("All 62 actions agree with Lean. Only B0 enters Z, by 1RZ.")
    return rules


def startup(rules):
    statement = ("theorem startup : Reach physical 465 (cold 10 32) "
                 "(L 22 ((enc (fields [1,1,1,1,3,1,1])).reverse ++ [0]) O) :=")
    need(statement in " ".join(source("BudCold").split()), "Bud.startup mismatch")
    ones = set()
    q = x = 0
    for step in range(1, 466):
        w, move, q = rules[2*q + (x in ones)]
        need(q < 31, f"early halt at step {step}")
        if w:
            ones.add(x)
        else:
            ones.discard(x)
        x += move

    # Each field is S followed by n copies of O. L scans the last field bit.
    fields = "".join("010" + "11"*n for n in (1, 1, 1, 1, 3, 1, 1))
    need((q, x) == (22, 29), "wrong state or head position")
    tape = "0" + fields + "11"
    need(ones == {x - len(fields) + i for i, b in enumerate(tape) if b == "1"},
         "wrong tape at startup")
    print(f"After 465 steps from blank, state W scans cell 29. The full tape agrees ({len(ones)} ones).")


if __name__ == "__main__":
    startup(table())
