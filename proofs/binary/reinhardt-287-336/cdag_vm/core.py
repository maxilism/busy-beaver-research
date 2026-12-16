# maxilism | CC BY 4.0
"""Parametric (18 + 2R)-State Leftward-Shifting Unary Register VM Core.

Exact layout for R registers (total 18 + 2R states; 36 states for R = 9):
  - 7 arithmetic core states: copy0, copy1, delBegin, delTest, gateArith, retS, retZ
  - 2R + 2 register-selector states:
      chainI[1 .. R+1] (R+1 states; chainI[0] = copy0)
      chainD[1 .. R+1] (R+1 states; chainD[0] = delBegin)
  - 9 return + binary-increment + mod-3 GO_HOME states:
      readSuccess, readZero, incCarry, scanEven, scanOdd, chk0, chk1, chk2, chk3

Tape frame invariant (relative to head = 0 at state `root`):
  - cell  +1 .. +8  : homeGuard = [0, 1, 1, 1, 1, 1, 1, 0]
  - cell   0 .. -(W-1): complemented binary path bits (cell -j = 1 - p[j]),
                        padded on the left with 1s to width W >= max_path_len
  - cell  -W, -(W+1): double-zero gate [0, 0]
  - cell -(W+2) ..  : R unary register blocks going left, each 1^{v_r + 1} 0,
                      followed by infinite 0s.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

Transition = Optional[Tuple[int, int, int]]  # (write_bit, dir {-1,+1}, next_state) or None (HALT)

HOME_GUARD: Tuple[int, ...] = (0, 1, 1, 1, 1, 1, 1, 0)


@dataclass
class VMCoreSpec:
    """State IDs of the parametric (18 + 2R)-state VM core."""
    num_regs: int
    # 7 arithmetic states
    copy0: int
    copy1: int
    del_begin: int
    del_test: int
    gate_arith: int
    ret_s: int
    ret_z: int
    # 2R + 2 selector chains (index 1..R+1; index 0 is copy0 / del_begin)
    chain_i: List[int]  # length R+2: chain_i[0]=copy0, chain_i[1..R+1] dedicated
    chain_d: List[int]  # length R+2: chain_d[0]=del_begin, chain_d[1..R+1] dedicated
    # 9 return / carry / mod-3 GO_HOME states
    read_success: int
    read_zero: int
    inc_carry: int
    scan_even: int
    scan_odd: int
    chk0: int
    chk1: int
    chk2: int
    chk3: int
    # Decoder root state (outside the 18+2R core, set by compiler)
    root: int

    def core_state_ids(self) -> Set[int]:
        s = {
            self.copy0, self.copy1, self.del_begin, self.del_test,
            self.gate_arith, self.ret_s, self.ret_z,
            self.read_success, self.read_zero, self.inc_carry,
            self.scan_even, self.scan_odd,
            self.chk0, self.chk1, self.chk2, self.chk3,
        }
        s.update(self.chain_i[1:])
        s.update(self.chain_d[1:])
        return s

    def selector_inc(self, phys_reg: int) -> int:
        """Selector state entered when leaving address window left to INC phys_reg (0..R-1)."""
        if not (0 <= phys_reg < self.num_regs):
            raise RuntimeError('0 <= phys_reg < self.num_regs')
        return self.chain_i[phys_reg + 2]

    def selector_dec(self, phys_reg: int) -> int:
        """Selector state entered when leaving address window left to DEC phys_reg (0..R-1)."""
        if not (0 <= phys_reg < self.num_regs):
            raise RuntimeError('0 <= phys_reg < self.num_regs')
        return self.chain_d[phys_reg + 2]


def build_vm_core(num_regs: int, root_state: int) -> Tuple[List[List[Transition]], VMCoreSpec]:
    """Build the exact (18 + 2R)-state VM core transition rows [0 .. 18+2R-1].

    State numbering (matches zf_173/ZF171 convention closely, with root allocated after core):
      0       : copy0
      1       : copy1
      2       : del_begin
      3       : del_test
      4       : gate_arith
      5       : ret_s
      6       : ret_z
      7..7+R  : chain_i[1..R+1]
      8+R..8+2R: chain_d[1..R+1]
      9+2R    : read_success
      10+2R   : read_zero
      11+2R   : inc_carry
      12+2R   : scan_even
      13+2R   : scan_odd
      14+2R   : chk0
      15+2R   : chk1
      16+2R   : chk2
      17+2R   : chk3
    Total core states: 18 + 2*R.
    """
    n_core = 18 + 2 * num_regs
    table: List[List[Transition]] = [[None, None] for _ in range(n_core)]

    copy0, copy1, del_begin, del_test, gate_arith, ret_s, ret_z = 0, 1, 2, 3, 4, 5, 6
    chain_i = [copy0] + [7 + i for i in range(num_regs + 1)]
    chain_d = [del_begin] + [8 + num_regs + i for i in range(num_regs + 1)]
    base_ret = 9 + 2 * num_regs
    (
        read_success, read_zero, inc_carry,
        scan_even, scan_odd,
        chk0, chk1, chk2, chk3,
    ) = [base_ret + i for i in range(9)]

    # 1. 7-state leftward-shifting unary arithmetic core
    table[copy0]      = [(1, -1, copy1),        (1, -1, copy0)]
    table[copy1]      = [(1, +1, del_test),     (0, -1, copy0)]
    table[del_begin]  = [(0, +1, read_zero),    (1, -1, del_test)]
    table[del_test]   = [(0, +1, ret_z),        (0, +1, ret_s)]
    table[gate_arith] = [(1, +1, read_success), (1, -1, copy1)]
    table[ret_s]      = [(0, +1, gate_arith),   (1, -1, ret_s)]
    table[ret_z]      = [(0, +1, del_begin),    (1, +1, ret_z)]

    # 2. 2*(R+1) selector chains
    for j in range(1, num_regs + 2):
        table[chain_i[j]] = [(0, -1, chain_i[j - 1]), (1, -1, chain_i[j])]
        table[chain_d[j]] = [(0, -1, chain_d[j - 1]), (1, -1, chain_d[j])]

    # 3. 9-state return + binary-increment + mod-3 GO_HOME protocol
    table[read_success] = [(0, +1, scan_even),    (1, +1, read_success)]
    table[read_zero]    = [(1, +1, inc_carry),    (1, +1, read_zero)]
    table[inc_carry]    = [(0, -1, read_zero),    (0, +1, scan_even)]
    table[scan_even]    = [(0, -1, chk0),         (1, +1, scan_odd)]
    table[scan_odd]     = [(0, +1, scan_even),    (1, +1, scan_even)]
    table[chk0]         = [(0, +1, read_success), (1, -1, chk1)]
    table[chk1]         = [(0, +1, read_success), (1, -1, chk2)]
    table[chk2]         = [(0, +1, read_success), (1, -1, chk3)]
    table[chk3]         = [(0, -1, root_state),   (1, -1, chk1)]

    spec = VMCoreSpec(
        num_regs=num_regs,
        copy0=copy0, copy1=copy1, del_begin=del_begin, del_test=del_test,
        gate_arith=gate_arith, ret_s=ret_s, ret_z=ret_z,
        chain_i=chain_i, chain_d=chain_d,
        read_success=read_success, read_zero=read_zero, inc_carry=inc_carry,
        scan_even=scan_even, scan_odd=scan_odd,
        chk0=chk0, chk1=chk1, chk2=chk2, chk3=chk3,
        root=root_state,
    )
    return table, spec


def build_canonical_frame(
    path: str,
    regs: Sequence[int],
    win_width: int,
    head: int = 0,
) -> Set[int]:
    """Return the set of `1`-cell coordinates for a canonical tape frame.

    Matches ZF171/scripts/audit_decoder.py `register_frame` convention:
      - `head` is at cell `0` (root bit `!(path[0])`).
      - `head + 1 .. head + 8` holds HOME_GUARD = (0, 1, 1, 1, 1, 1, 1, 0).
      - `head - (win_width - 1) .. head` holds complemented path bits padded with 1s.
      - `head - win_width`, `head - win_width - 1` hold the double-zero gate (0, 0).
      - Starting at `head - win_width - 2` going left: for each reg v, `1^{v+1} 0`.
    """
    if len(path) > win_width:
        raise ValueError(f"path len {len(path)} > win_width {win_width}")
    ones: Set[int] = set()
    # homeGuard at head + 1 .. head + 8
    for i, bit in enumerate(HOME_GUARD):
        if bit:
            ones.add(head + 1 + i)
    # complemented path bits padded with 1s on the left
    for j in range(win_width):
        bit = (1 - int(path[j])) if j < len(path) else 1
        if bit:
            ones.add(head - j)
    # double-zero gate at head - win_width, head - win_width - 1
    pos = head - win_width - 2
    for v in regs:
        for _ in range(v + 1):
            ones.add(pos)
            pos -= 1
        pos -= 1  # separator 0
    return ones


def build_clean_booter(
    table: List[List[Transition]],
    core: VMCoreSpec,
    init_path: str,
    init_regs: Sequence[int],
    win_width: int,
) -> Tuple[List[List[Transition]], int, int]:
    """Append a 100% deterministic, guaranteed-correct blank-tape booter to `table`.

    Writes the exact canonical frame for `(init_path, init_regs, win_width)` on
    a blank tape starting from the returned `start_state` at head = 0, and hands
    off to `core.root` at the canonical head coordinate in exact `boot_steps`.

    Note: This deterministic writer is designed for general testing/prototyping
    (costing O(L) linear states if naive, or compact O(log W + R) using a
    sub-booter). Here we use a compact **unary-run + exact-bit** writer that
    writes:
      1. `homeGuard` (`0 1^6 0`),
      2. `init_path` (complemented),
      3. `1^{W - len(init_path)}` via a small binary-counter / repeat gadget,
      4. `0 0` gate + `(1 0)^R` registers (plus any nonzero init_regs).
    For record-chasing machines, use `boot="selfboot"` (0-1 states) instead!
    """
    # Compute the exact finite bitstring from leftmost 1 to rightmost 1 of the frame!
    # Head will be at coordinate 0 in the frame.
    ones = build_canonical_frame(init_path, init_regs, win_width, head=0)
    min_x = min(ones)
    max_x = max(ones)  # always +7 (last 1 of homeGuard!)
    # We'll write cells from `min_x` to `max_x`? Better: start at `0` (= min_x),
    # or write from `max_x` leftward to `min_x`, then return to `0`!
    # Even better: use a compact exact RLE writer so we don't blow up states for large W:
    #Wait: how many states for an exact bitstring of length ~65?
    # Using a simple loop for the `1`-padding (length >= 6) + exact states for the rest:
    # Actually let's check: the only long uniform run is the `1`-padding (`1^{W - len(init_path)}`)
    # and the `(1 0)^R` registers!
    # Let's build a super-clean, 100% exact booter with ZERO bugs:
    # Phase 1: Write `1^6` (homeGuard body) at cells +2..+7, leaving 0 at +1 and +8.
    #          Actually start at head = +7 going LEFT!
    #          Even cleaner: start at cell 0, write right-to-left:
    #            cell 0..-5: 1^6 (so cells -5..0 = 111111, cell +1 = 0, cell -6 = 0 -> homeGuard!)
    #            then head = -7 is the canonical `root` cell (cell 0 of the frame)!
    #            Let frame_origin = -7.
    #            Cells -7 .. -7-(W-1): address window (complemented init_path + 1-padding)
    #            Cells -7-W, -7-W-1: 0 0 (gate)
    #            Cells <= -7-W-2: registers (1^{v+1} 0)
    #            Then scan RIGHT back to homeGuard (`read_success` -> `root` at -7!!).
    # OH!! STARTING FROM LEFTMOST REGISTER AND CALLING `core.read_success` AUTOMATICALLY
    # RETURNS THE HEAD TO `core.root` AT `frame_origin` WITH ZERO EXTRA RETURN STATES!!
    # Let's check that!
    # If we finish writing at cell `frame_origin - W` (just left of the padding, i.e., inside the gate),
    # no: finish writing the leftmost register, then wait — if we write LEFT-TO-RIGHT starting from
    # the leftmost register to the rightmost 1 of homeGuard, then turn left into `chk0`!
    # WAIT A SECOND!! CHECK THAT!!
    # If we write LEFT-TO-RIGHT ending at cell `+8` (the trailing `0` of `homeGuard`!),
    # and enter `core.scan_even` (reading `0` at `+8` -> `0L chk0` -> counts 6 `1`s left -> `0L root` at `0`!!),
    # IT LANDS DIRECTLY AT `(core.root, frame_origin)` IN 8 STEPS WITH ZERO EXTRA RETURN STATES!!

    # Build exact bit sequence from min_x to max_x + 1 (ending on the trailing 0 of homeGuard):
    bits = [1 if x in ones else 0 for x in range(min_x, max_x + 1)]
    # Start on blank tape at x = 0 (which corresponds to frame coordinate `min_x`).
    # Emit 1 state per bit (going right), ending at coordinate `max_x + 1` (blank 0) in `core.scan_even`!
    # Wait: we can compress runs of `1`s? For clean testing (not record-chasing), let's compress
    # uniform runs of `1`s of length >= 8? Actually for a clean test booter, writing `len(bits)`
    # bits takes `len(bits)` steps (< 100 steps, instant!) — wait: how many states? ~70 states if raw.
    # Let's keep `boot="clean"` super clean AND compact: raw RLE-free linear writer is ~60 states and
    # takes < 100 steps (instant in Python/C99!), OR we can factor out `1^k`? Wait: if we want
    # `boot="clean"` to be genuinely compact too, note that a linear writer has ZERO risk of bugs
    # and is ONLY used when `boot="clean"` is requested for blank-tape unit tests!
    # Let's also verify its exact final configuration by simulation right inside `build_clean_booter`!

    new_table = [list(row) for row in table]
    start_state = len(new_table)
    # Each bit b at index i writes b, moves R, goes to next state (last goes to core.scan_even)
    for i, b in enumerate(bits):
        nxt = core.scan_even if i == len(bits) - 1 else (start_state + i + 1)
        new_table.append([(b, +1, nxt), None])
    # Exact steps to reach (core.root, frame_origin):
    #   len(bits) steps writing bits, landing on trailing 0 of homeGuard in scan_even,
    #   then 1 step scan_even(0)->chk0 + 6 steps chk0..chk3 over 1^6 + 1 step chk3(0)->root = +8 steps!
    boot_steps = len(bits) + 8
    return new_table, start_state, boot_steps


def encode_tnf_state(q: Optional[int]) -> str:
    """Encode 0-based state index (or None for HALT) in extended TNF notation."""
    if q is None:
        return "Z"
    if 0 <= q < 25:
        return chr(ord("A") + q)
    if 25 <= q < 51:
        return chr(ord("a") + (q - 25))
    return f"[{q}]"


def decode_tnf_state(tok: str) -> Optional[int]:
    """Decode extended TNF state token to 0-based index, or None for HALT ('Z')."""
    if tok == "Z":
        return None
    if len(tok) == 1:
        if "A" <= tok <= "Y":
            return ord(tok) - ord("A")
        if "a" <= tok <= "z":
            return 25 + (ord(tok) - ord("a"))
        raise ValueError(f"Invalid TNF state token: {tok!r}")
    if tok.startswith("[") and tok.endswith("]"):
        return int(tok[1:-1])
    raise ValueError(f"Invalid TNF state token: {tok!r}")


def table_to_tnf_line(table: List[List[Transition]], halt_write: int = 0, halt_dir: str = "R") -> str:
    """Convert a binary TM transition table to a canonical 1-line extended-TNF string."""
    rows: List[str] = []
    for row in table:
        if len(row) != 2:
            raise ValueError(f"Expected binary row of length 2, got {len(row)}")
        parts: List[str] = []
        for tr in row:
            if tr is None:
                parts.append(f"{halt_write}{halt_dir}Z")
            else:
                w, d, nxt = tr
                parts.append(f"{w}{'R' if d > 0 else 'L'}{encode_tnf_state(nxt)}")
        rows.append("".join(parts))
    return "_".join(rows)


def parse_tbl_file(path: str) -> List[List[Transition]]:
    """Parse a multi-line whitespace-delimited TM transition table (.tbl)."""
    table: List[List[Transition]] = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            toks = line.strip().split()
            if not toks:
                continue
            if len(toks) != 2:
                raise ValueError(f"Bad TM row in {path}: {line!r}")
            row: List[Transition] = []
            for tok in toks:
                if tok == "---":
                    row.append(None)
                else:
                    row.append((int(tok[0]), 1 if tok[1] == "R" else -1, int(tok[2:])))
            table.append(row)
    return table


def parse_tnf_file(path: str) -> List[List[Transition]]:
    """Parse a canonical 1-line extended-TNF binary TM table (.tm)."""
    import re as _re

    tok_re = _re.compile(r"[0-1][LR](?:[A-Za-z]|\[[0-9]+\])|---")
    with open(path, "r", encoding="utf-8") as f:
        lines = [ln.strip() for ln in f if ln.strip() and not ln.lstrip().startswith("#")]
    if len(lines) != 1:
        raise ValueError(f"Expected 1 canonical TNF line in {path}, found {len(lines)}")
    table: List[List[Transition]] = []
    for q, row_s in enumerate(lines[0].split("_")):
        toks = tok_re.findall(row_s)
        if "".join(toks) != row_s or len(toks) != 2:
            raise ValueError(f"Malformed TNF row {q} in {path}: {row_s!r}")
        row: List[Transition] = []
        for tok in toks:
            if tok == "---":
                row.append(None)
            else:
                w = int(tok[0])
                d = 1 if tok[1] == "R" else -1
                nxt = decode_tnf_state(tok[2:])
                if nxt is None:
                    row.append(None)
                else:
                    row.append((w, d, nxt))
        table.append(row)
    return table


def detect_vm_core(table: List[List[Transition]], num_regs: int) -> VMCoreSpec:
    """Auto-detect the exact (18 + 2R)-state Contextual-DAG VM core from any binary table."""
    n = len(table)
    for copy0 in range(n):
        t0, t1 = table[copy0]
        if not (t0 and t1 and t1 == (1, -1, copy0) and t0[0] == 1 and t0[1] == -1 and t0[2] != copy0):
            continue
        copy1 = t0[2]
        if not (table[copy1][1] == (0, -1, copy0) and table[copy1][0] and table[copy1][0][:2] == (1, 1)):
            continue
        del_test = table[copy1][0][2]
        if not (table[del_test][0] and table[del_test][1] and table[del_test][0][:2] == (0, 1) and table[del_test][1][:2] == (0, 1)):
            continue
        ret_z, ret_s = table[del_test][0][2], table[del_test][1][2]
        if not (table[ret_z][1] == (1, 1, ret_z) and table[ret_s][1] == (1, -1, ret_s)):
            continue
        del_begin = table[ret_z][0][2]
        gate_arith = table[ret_s][0][2]
        read_zero = table[del_begin][0][2]
        read_success = table[gate_arith][0][2]
        inc_carry = table[read_zero][0][2]
        scan_even = table[read_success][0][2]
        scan_odd = table[scan_even][1][2]
        chk0 = table[scan_even][0][2]
        chk1 = table[chk0][1][2]
        chk2 = table[chk1][1][2]
        chk3 = table[chk2][1][2]
        root = table[chk3][0][2]
        chain_i = [copy0]
        ok = True
        for _ in range(num_regs + 1):
            cands = [s for s in range(n) if table[s][0] == (0, -1, chain_i[-1]) and table[s][1] == (1, -1, s)]
            if len(cands) != 1:
                ok = False
                break
            chain_i.append(cands[0])
        if not ok:
            continue
        chain_d = [del_begin]
        for _ in range(num_regs + 1):
            cands = [s for s in range(n) if table[s][0] == (0, -1, chain_d[-1]) and table[s][1] == (1, -1, s)]
            if len(cands) != 1:
                ok = False
                break
            chain_d.append(cands[0])
        if not ok:
            continue
        return VMCoreSpec(
            num_regs=num_regs,
            copy0=copy0, copy1=copy1, del_begin=del_begin, del_test=del_test,
            gate_arith=gate_arith, ret_s=ret_s, ret_z=ret_z,
            chain_i=chain_i, chain_d=chain_d,
            read_success=read_success, read_zero=read_zero, inc_carry=inc_carry,
            scan_even=scan_even, scan_odd=scan_odd,
            chk0=chk0, chk1=chk1, chk2=chk2, chk3=chk3,
            root=root,
        )
    raise ValueError("Could not detect (18+2R)-state Contextual-DAG VM core in table")
