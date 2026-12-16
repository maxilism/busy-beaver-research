"""Replay the 49/50 first-level budgets in BB(6) machine 66813.

Run with Python 3.9+ and gmpy2: python3 budget_pair.py
To install the dependency: python3 -m pip install gmpy2

Digit and physical reset rules: Busy Beaver Explorer, commit db008f3026fb56dd17ca54e1bd37fef65599505d,
holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/lean/{DigitMap,Resets,NearEmpty}.lean.
The block identity is orb_split in DigitClosed.lean. Copyright 2026 maxilism, CC BY 4.0.
"""

from functools import cache
from gmpy2 import mpz

OFFSET = (15, 27, 47, 35, 36)
COST = (4, 5, 8, 3, 2)


def direct(register, updates):
    spent = 0
    for _ in range(updates):
        quotient, digit = divmod(register, 10)
        row = int(digit) // 2
        spent += COST[row]
        register = 31 * quotient + OFFSET[row]
    return register, spent


@cache
def powers(length):
    return mpz(10) ** length, mpz(31) ** length


def replay(register, updates):
    """Return the exact register and total word cost after the indicated updates."""
    if updates <= 128:
        return direct(register, updates)
    length = updates // 2
    decimal, multiplier = powers(length)
    high, low = divmod(register, decimal)
    # In the first 'length' updates only 'low' affects the rows and their costs.
    # The initial difference 10^length * high becomes 31^length * high.
    middle, first_cost = replay(low, length)
    end, second_cost = replay(middle + multiplier * high, updates - length)
    return end, first_cost + second_cost


def require(condition, description):
    if not condition:
        raise ValueError(description)


def main():
    # Include actual nonzero high parts in the comparison with single updates.
    for length in (127, 128, 129, 256, 513):
        seed = mpz(22) + 73 * mpz(10) ** (length // 2)
        require(replay(seed, length) == direct(seed, length), "block identity failed")

    x, cost = direct(22, 11)
    n = 10 + 31 * (x // 10)
    require((x, cost, n) == (7_908_415, 45, 24_516_081), "level 1 prefix")
    require(x % 10 // 2 == 2, "level 1 reset row")
    print(f"Level 1: 11 updates, x = {x}, cost = {cost}, row 2")

    budgets = []
    for words in (53, 54):
        first_budget = words - 4  # level_start
        left = first_budget - cost
        require(left in (4, 5) and left < COST[2], "level 1 balance")
        # reset2 spends four words and adds 32 to n. Row 0 on s1 then
        # supplies the next tape tail by s1_r0_t0 or s1_r0_t1.
        new_n = n + 32
        next_tail = new_n - 2 if left == 4 else new_n
        budgets.append(next_tail - 4)
        print(f"Tail {words}: digit budget {first_budget}, left {left}, "
              f"level 2 digit budget {budgets[-1]}")
    require(budgets == [24_516_107, 24_516_109], "level 2 entry")

    updates = 5_570_999
    x, cost = replay(mpz(22), updates)
    require((cost, x % 100) == (24_516_105, 85), "level 2 prefix")
    row = int(x % 10) // 2
    balances = [budget - cost for budget in budgets]
    require(row == 2 and balances == [2, 4], "level 2 endpoints")
    # All costs are positive, so both budgets pay for the entire prefix.
    print(f"Level 2: {updates} updates, x mod 100 = {x % 100}, cost = {cost}")
    print("Tail 53: row 2, two words remain -> halt (s2_r2_t2_halts)")
    print("Tail 54: row 2, four words remain -> row 0, zero remain "
          "-> runs forever (reset2, s2_r0_t0_never_halts)")


if __name__ == "__main__":
    main()
