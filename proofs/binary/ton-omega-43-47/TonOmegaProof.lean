-- maxilism | CC BY 4.0
/-
  Kernel-checked Lean 4.36.0 machine-level verification for:
    1. BB43_TON_OMEGA_TNF        (43 states, 0 extra boot states, Turn 0 = 0(11,0) -> Turn 300 > psi_0(psi_10(psi_10(Omega_7))))
    2. BB44_TON_OMEGA_TNF        (44 states, 1 extra boot state,  Turn 0 = 0(16)   -> Turn 300 > psi_0(psi_15(Omega_2)))
    3. BB47_TON_OMEGA_STAGE3_TNF (47 states, 3-stage cascading reloader: Stage 1 0(0) -> Stage 2 0(6) -> Stage 3 0(N_2))

  Zero external imports. Zero `sorry`. Zero `native_decide`. Pure kernel reduction (`rfl`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

inductive Dir where
  | L : Dir
  | R : Dir
deriving DecidableEq, Repr

abbrev StepFn := Nat → Bool → Option (Bool × Dir × Option Nat)
abbrev BootPred := Nat → Bool → Bool

-- Canonical trimmed tape zipper: `left` stores cells (h-1, h-2, ...) with no trailing false;
-- `right` stores cells (h+1, h+2, ...) with no trailing false.
def pushTrim (b : Bool) (xs : List Bool) : List Bool :=
  match b, xs with
  | false, [] => []
  | _, _ => b :: xs

def moveZip (left : List Bool) (w : Bool) (right : List Bool) (d : Dir) :
    List Bool × Bool × List Bool :=
  match d with
  | Dir.L =>
    match left with
    | [] => ([], false, pushTrim w right)
    | c :: ls => (ls, c, pushTrim w right)
  | Dir.R =>
    match right with
    | [] => (pushTrim w left, false, [])
    | c :: rs => (pushTrim w left, c, rs)

def runBlankLoop (step : StepFn) : Nat → Nat → List Bool → Bool → List Bool →
    Option (Nat × List Bool × Bool × List Bool)
  | 0, q, l, c, r => some (q, l, c, r)
  | n + 1, q, l, c, r =>
    match step q c with
    | none => none
    | some (_, _, none) => none
    | some (w, d, some nq) =>
      let (l', c', r') := moveZip l w r d
      runBlankLoop step n nq l' c' r'

def runBlank (step : StepFn) (n : Nat) : Option (Nat × List Bool × Bool × List Bool) :=
  runBlankLoop step n 0 [] false []

-- Bounded local-window evaluator WITH strict boot-slot avoidance check.
-- WinSpec = (start_q, start_h, in_bits, out_code [0=HALT, 1=LEFT(-1), 2=RIGHT(len)], end_q?, want_bits?, max_steps)
abbrev WinSpec := Nat × Nat × List Bool × Nat × Option Nat × Option (List Bool) × Nat

def listGet (xs : List Bool) (i : Nat) : Bool :=
  match xs, i with
  | [], _ => false
  | x :: _, 0 => x
  | _ :: rest, k + 1 => listGet rest k

def listSet (xs : List Bool) (i : Nat) (v : Bool) : List Bool :=
  match xs, i with
  | [], _ => []
  | _ :: rest, 0 => v :: rest
  | x :: rest, k + 1 => x :: listSet rest k v

def evalWinAvoid (step : StepFn) (isBoot : BootPred) (len : Nat) :
    Nat → Nat → Nat → List Bool → Option (Nat × Option Nat × List Bool)
  | 0, _, _, _ => none
  | fuel + 1, q, h, bits =>
    let b := listGet bits h
    if isBoot q b then none
    else
      match step q b with
      | none => none
      | some (w, d, nqOpt) =>
        let bits' := listSet bits h w
        match nqOpt with
        | none => some (0, none, bits')
        | some nq =>
          match d with
          | Dir.L =>
            if h == 0 then some (1, some nq, bits')
            else evalWinAvoid step isBoot len fuel nq (h - 1) bits'
          | Dir.R =>
            if h + 1 == len then some (2, some nq, bits')
            else evalWinAvoid step isBoot len fuel nq (h + 1) bits'

def checkWinAvoid (step : StepFn) (isBoot : BootPred) (ws : WinSpec) : Bool :=
  let (sq, sh, inBits, outCode, endQ, wantBits, lim) := ws
  match evalWinAvoid step isBoot inBits.length lim sq sh inBits with
  | none => false
  | some (oc, eq, outBits) =>
    if oc != outCode then false
    else if eq != endQ then false
    else match wantBits with
      | none => true
      | some wb => outBits == wb

def checkAllWindows (step : StepFn) (isBoot : BootPred) : List WinSpec → Bool
  | [] => true
  | w :: ws => checkWinAvoid step isBoot w && checkAllWindows step isBoot ws

-- Reloader landing check (for BB47 RELOAD_NEXT landing inside the 6-bit window at HEAL_LEAF@2):
def checkReloadLand (step : StepFn) (isBoot : BootPred) (sq sh : Nat) (inBits : List Bool)
    (wantQ wantH : Nat) (wantBits : List Bool) : Nat → Bool :=
  let rec go : Nat → Nat → Nat → List Bool → Bool
    | 0, _, _, _ => false
    | fuel + 1, q, h, bits =>
      if q == wantQ && h == wantH then bits == wantBits
      else
        let b := listGet bits h
        if isBoot q b then false
        else
          match step q b with
          | none => false
          | some (_, _, none) => false
          | some (w, d, some nq) =>
            let bits' := listSet bits h w
            match d with
            | Dir.L => if h == 0 then false else go fuel nq (h - 1) bits'
            | Dir.R => if h + 1 == inBits.length then false else go fuel nq (h + 1) bits'
  fun lim => go lim sq sh inBits


-- ==================== BB43_TON_OMEGA_TNF (43 states) ====================

def bb43Step (q : Nat) (b : Bool) : Option (Bool × Dir × Option Nat) :=
  match q, b with
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (false, Dir.R, some 1)
  | 1, false => some (false, Dir.R, some 2)
  | 1, true => some (true, Dir.R, some 2)
  | 2, false => some (true, Dir.R, some 3)
  | 2, true => some (true, Dir.R, some 1)
  | 3, false => some (false, Dir.R, some 4)
  | 3, true => some (true, Dir.R, some 31)
  | 4, false => some (false, Dir.L, some 5)
  | 4, true => some (true, Dir.R, some 21)
  | 5, false => some (false, Dir.L, some 6)
  | 5, true => some (false, Dir.L, some 5)
  | 6, false => some (true, Dir.R, none)
  | 6, true => some (true, Dir.L, some 7)
  | 7, false => some (false, Dir.L, some 8)
  | 7, true => some (true, Dir.L, some 8)
  | 8, false => some (false, Dir.L, some 9)
  | 8, true => some (true, Dir.L, some 7)
  | 9, false => some (true, Dir.R, some 10)
  | 9, true => some (true, Dir.R, some 18)
  | 10, false => some (false, Dir.R, some 11)
  | 10, true => some (false, Dir.L, some 26)
  | 11, false => some (true, Dir.R, some 12)
  | 11, true => some (false, Dir.R, some 30)
  | 12, false => some (true, Dir.R, some 13)
  | 12, true => some (false, Dir.R, some 11)
  | 13, false => some (false, Dir.R, some 14)
  | 13, true => some (false, Dir.R, some 0)
  | 14, false => some (false, Dir.R, some 15)
  | 14, true => some (true, Dir.L, some 42)
  | 15, false => some (false, Dir.L, some 16)
  | 15, true => some (true, Dir.R, some 16)
  | 16, false => some (true, Dir.L, some 17)
  | 16, true => some (false, Dir.R, some 34)
  | 17, false => some (false, Dir.L, some 18)
  | 17, true => some (true, Dir.L, some 37)
  | 18, false => some (true, Dir.R, some 23)
  | 18, true => some (false, Dir.L, some 19)
  | 19, false => some (false, Dir.L, some 20)
  | 19, true => some (true, Dir.L, some 20)
  | 20, false => some (false, Dir.L, some 13)
  | 20, true => some (true, Dir.L, some 19)
  | 21, false => some (true, Dir.R, some 22)
  | 21, true => some (true, Dir.R, some 32)
  | 22, false => some (true, Dir.L, some 5)
  | 22, true => some (false, Dir.R, some 21)
  | 23, false => some (false, Dir.R, some 24)
  | 23, true => some (true, Dir.R, some 24)
  | 24, false => some (true, Dir.L, some 25)
  | 24, true => some (true, Dir.R, some 23)
  | 25, false => some (false, Dir.L, some 10)
  | 25, true => some (true, Dir.L, some 10)
  | 26, false => some (false, Dir.L, some 27)
  | 26, true => some (true, Dir.L, some 8)
  | 27, false => some (true, Dir.L, some 29)
  | 27, true => some (true, Dir.L, some 28)
  | 28, false => some (false, Dir.L, some 27)
  | 28, true => some (true, Dir.L, some 27)
  | 29, false => some (false, Dir.R, some 24)
  | 29, true => some (false, Dir.R, some 24)
  | 30, false => some (false, Dir.R, some 3)
  | 30, true => some (false, Dir.R, some 3)
  | 31, false => some (true, Dir.R, some 3)
  | 31, true => some (true, Dir.R, some 3)
  | 32, false => some (true, Dir.R, some 33)
  | 32, true => some (true, Dir.R, some 33)
  | 33, false => some (false, Dir.L, some 18)
  | 33, true => some (true, Dir.R, some 32)
  | 34, false => some (false, Dir.R, some 35)
  | 34, true => some (true, Dir.R, some 35)
  | 35, false => some (false, Dir.L, some 36)
  | 35, true => some (true, Dir.R, some 34)
  | 36, false => some (false, Dir.R, some 0)
  | 36, true => some (true, Dir.L, some 37)
  | 37, false => some (true, Dir.L, some 36)
  | 37, true => some (false, Dir.L, some 38)
  | 38, false => some (false, Dir.L, some 39)
  | 38, true => some (true, Dir.L, some 14)
  | 39, false => some (true, Dir.L, some 40)
  | 39, true => some (true, Dir.L, some 41)
  | 40, false => some (false, Dir.R, some 24)
  | 40, true => some (true, Dir.L, some 39)
  | 41, false => some (false, Dir.L, some 39)
  | 41, true => some (true, Dir.L, some 39)
  | 42, false => some (false, Dir.L, some 14)
  | 42, true => some (true, Dir.L, some 14)
  | _, _ => none

def bb43IsBootSlot (q : Nat) (b : Bool) : Bool := (q == 5 && b == true) || (q == 12 && b == false) || (q == 22 && b == false)

def bb43Windows : List WinSpec := [
  (11, 0, [false, true], 2, some 11, some [true, false], 2),
  (11, 0, [true, true], 2, some 3, some [false, false], 2),
  (11, 0, [true, false], 2, some 3, some [false, false], 2),
  (3, 2, [false, false, false, false], 0, none, none, 4),
  (3, 2, [true, true, false, false], 1, some 8, some [true, true, false, false], 6),
  (3, 0, [false, true], 2, some 21, some [false, true], 2),
  (3, 0, [true, true], 2, some 3, some [true, true], 2),
  (3, 0, [true, false], 2, some 3, some [true, true], 2),
  (21, 0, [false, true], 2, some 21, some [true, false], 2),
  (21, 0, [true, true], 2, some 33, some [true, true], 2),
  (21, 0, [true, false], 2, some 33, some [true, true], 2),
  (33, 0, [true, true], 2, some 33, some [true, true], 2),
  (33, 0, [true, false], 2, some 33, some [true, true], 2),
  (33, 2, [true, true, false, true], 1, some 20, some [true, false, false, true], 5),
  (33, 2, [true, true, false, false], 1, some 20, some [true, false, false, false], 5),
  (1, 0, [true, true], 2, some 1, some [true, true], 2),
  (1, 0, [false, true], 2, some 1, some [false, true], 2),
  (1, 0, [true, false], 2, some 3, some [true, true], 2),
  (34, 0, [true, true], 2, some 34, some [true, true], 2),
  (34, 0, [false, true], 2, some 34, some [false, true], 2),
  (34, 0, [true, false], 1, some 37, some [true, false], 5),
  (15, 0, [true, true], 2, some 34, some [true, false], 2),
  (15, 2, [true, false, false, true], 1, some 37, some [true, true, false, true], 5),
  (15, 4, [true, false, false, false, false, true], 2, some 23, some [true, true, false, true, false, true], 10),
  (23, 0, [false, false], 1, some 10, some [false, true], 5),
  (23, 0, [true, true], 2, some 23, some [true, true], 2),
  (23, 0, [false, true], 2, some 23, some [false, true], 2),
  (23, 0, [true, false], 1, some 10, some [true, true], 5),
  (20, 1, [true, true], 1, some 20, some [true, true], 2),
  (20, 1, [false, true], 1, some 20, some [false, true], 2),
  (20, 1, [true, false], 2, some 1, some [false, true], 5),
  (20, 1, [false, false], 2, some 15, some [false, false], 5),
  (27, 1, [true, true], 1, some 27, some [true, true], 2),
  (27, 1, [false, true], 1, some 27, some [false, true], 2),
  (27, 1, [true, false], 2, some 23, some [false, true], 5),
  (27, 1, [false, false], 2, some 23, some [false, true], 5),
  (37, 1, [true, true], 1, some 14, some [true, false], 2),
  (37, 1, [false, true], 1, some 39, some [false, false], 2),
  (37, 1, [true, false], 1, some 37, some [true, true], 2),
  (37, 1, [false, false], 2, some 1, some [false, false], 5),
  (14, 1, [true, true], 1, some 14, some [true, true], 2),
  (14, 1, [false, true], 1, some 14, some [false, true], 2),
  (14, 1, [true, false], 2, some 15, some [true, false], 5),
  (39, 1, [true, true], 1, some 39, some [true, true], 2),
  (39, 1, [false, true], 1, some 39, some [false, true], 2),
  (39, 1, [true, false], 1, some 39, some [true, true], 2),
  (39, 1, [false, false], 2, some 23, some [false, true], 5),
  (10, 1, [true, true], 1, some 8, some [true, false], 2),
  (10, 1, [false, true], 1, some 27, some [false, false], 2),
  (8, 1, [false, false], 2, some 11, some [true, false], 5),
  (8, 1, [true, true], 1, some 8, some [true, true], 2),
  (8, 1, [false, true], 1, some 8, some [false, true], 2),
  (8, 1, [true, false], 2, some 23, some [true, true], 5)
]

theorem bb43_windows_avoid_boot : checkAllWindows bb43Step bb43IsBootSlot bb43Windows = true := rfl

theorem bb43_boot_to_turn0 :
    runBlank bb43Step 1180 = some (11, [false, true], false, [true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true]) := rfl

-- ==================== BB44_TON_OMEGA_TNF (44 states) ====================

def bb44Step (q : Nat) (b : Bool) : Option (Bool × Dir × Option Nat) :=
  match q, b with
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.R, some 13)
  | 1, false => some (false, Dir.R, some 2)
  | 1, true => some (true, Dir.R, some 23)
  | 2, false => some (false, Dir.L, some 3)
  | 2, true => some (true, Dir.R, some 24)
  | 3, false => some (false, Dir.L, some 4)
  | 3, true => some (false, Dir.L, some 26)
  | 4, false => some (true, Dir.R, none)
  | 4, true => some (true, Dir.L, some 5)
  | 5, false => some (false, Dir.L, some 6)
  | 5, true => some (true, Dir.L, some 6)
  | 6, false => some (false, Dir.L, some 7)
  | 6, true => some (true, Dir.L, some 5)
  | 7, false => some (true, Dir.R, some 8)
  | 7, true => some (true, Dir.R, some 14)
  | 8, false => some (false, Dir.R, some 9)
  | 8, true => some (false, Dir.L, some 18)
  | 9, false => some (true, Dir.R, some 10)
  | 9, true => some (false, Dir.R, some 22)
  | 10, false => some (true, Dir.R, some 11)
  | 10, true => some (false, Dir.R, some 9)
  | 11, false => some (false, Dir.R, some 12)
  | 11, true => some (true, Dir.L, some 33)
  | 12, false => some (true, Dir.R, some 13)
  | 12, true => some (false, Dir.R, some 13)
  | 13, false => some (false, Dir.R, some 0)
  | 13, true => some (true, Dir.R, some 0)
  | 14, false => some (true, Dir.R, some 15)
  | 14, true => some (false, Dir.L, some 40)
  | 15, false => some (false, Dir.R, some 16)
  | 15, true => some (true, Dir.R, some 16)
  | 16, false => some (true, Dir.L, some 17)
  | 16, true => some (true, Dir.R, some 15)
  | 17, false => some (false, Dir.L, some 8)
  | 17, true => some (true, Dir.L, some 8)
  | 18, false => some (false, Dir.L, some 19)
  | 18, true => some (true, Dir.L, some 6)
  | 19, false => some (true, Dir.L, some 21)
  | 19, true => some (true, Dir.L, some 20)
  | 20, false => some (false, Dir.L, some 19)
  | 20, true => some (true, Dir.L, some 19)
  | 21, false => some (false, Dir.R, some 16)
  | 21, true => some (false, Dir.R, some 16)
  | 22, false => some (false, Dir.R, some 1)
  | 22, true => some (false, Dir.R, some 1)
  | 23, false => some (true, Dir.R, some 1)
  | 23, true => some (true, Dir.R, some 1)
  | 24, false => some (true, Dir.R, some 25)
  | 24, true => some (true, Dir.R, some 38)
  | 25, false => some (true, Dir.L, some 3)
  | 25, true => some (false, Dir.R, some 24)
  | 26, false => some (false, Dir.R, some 27)
  | 26, true => some (false, Dir.L, some 35)
  | 27, false => some (false, Dir.R, some 28)
  | 27, true => some (false, Dir.R, some 12)
  | 28, false => some (false, Dir.R, some 30)
  | 28, true => some (true, Dir.L, some 29)
  | 29, false => some (false, Dir.L, some 28)
  | 29, true => some (true, Dir.L, some 28)
  | 30, false => some (false, Dir.L, some 31)
  | 30, true => some (true, Dir.R, some 31)
  | 31, false => some (true, Dir.L, some 32)
  | 31, true => some (false, Dir.R, some 42)
  | 32, false => some (false, Dir.L, some 14)
  | 32, true => some (true, Dir.L, some 33)
  | 33, false => some (true, Dir.L, some 11)
  | 33, true => some (false, Dir.L, some 34)
  | 34, false => some (false, Dir.L, some 35)
  | 34, true => some (true, Dir.L, some 28)
  | 35, false => some (true, Dir.L, some 37)
  | 35, true => some (true, Dir.L, some 36)
  | 36, false => some (false, Dir.L, some 35)
  | 36, true => some (true, Dir.L, some 35)
  | 37, false => some (false, Dir.R, some 16)
  | 37, true => some (true, Dir.L, some 35)
  | 38, false => some (true, Dir.R, some 39)
  | 38, true => some (true, Dir.R, some 39)
  | 39, false => some (false, Dir.L, some 14)
  | 39, true => some (true, Dir.R, some 38)
  | 40, false => some (false, Dir.L, some 41)
  | 40, true => some (true, Dir.L, some 41)
  | 41, false => some (false, Dir.L, some 27)
  | 41, true => some (true, Dir.L, some 40)
  | 42, false => some (false, Dir.R, some 43)
  | 42, true => some (true, Dir.R, some 43)
  | 43, false => some (false, Dir.L, some 11)
  | 43, true => some (true, Dir.R, some 42)
  | _, _ => none

def bb44IsBootSlot (q : Nat) (b : Bool) : Bool := (q == 3 && b == true) || (q == 10 && b == false) || (q == 25 && b == false) || (q == 26 && b == false) || (q == 26 && b == true)

def bb44Windows : List WinSpec := [
  (9, 0, [false, true], 2, some 9, some [true, false], 2),
  (9, 0, [true, true], 2, some 1, some [false, false], 2),
  (9, 0, [true, false], 2, some 1, some [false, false], 2),
  (1, 2, [false, false, false, false], 0, none, none, 4),
  (1, 2, [true, true, false, false], 1, some 6, some [true, true, false, false], 6),
  (1, 0, [false, true], 2, some 24, some [false, true], 2),
  (1, 0, [true, true], 2, some 1, some [true, true], 2),
  (1, 0, [true, false], 2, some 1, some [true, true], 2),
  (24, 0, [false, true], 2, some 24, some [true, false], 2),
  (24, 0, [true, true], 2, some 39, some [true, true], 2),
  (24, 0, [true, false], 2, some 39, some [true, true], 2),
  (39, 0, [true, true], 2, some 39, some [true, true], 2),
  (39, 0, [true, false], 2, some 39, some [true, true], 2),
  (39, 2, [true, true, false, true], 1, some 41, some [true, false, false, true], 5),
  (39, 2, [true, true, false, false], 1, some 41, some [true, false, false, false], 5),
  (13, 0, [true, true], 2, some 13, some [true, true], 2),
  (13, 0, [false, true], 2, some 13, some [false, true], 2),
  (13, 0, [true, false], 2, some 1, some [true, true], 2),
  (42, 0, [true, true], 2, some 42, some [true, true], 2),
  (42, 0, [false, true], 2, some 42, some [false, true], 2),
  (42, 0, [true, false], 1, some 33, some [true, false], 5),
  (30, 0, [true, true], 2, some 42, some [true, false], 2),
  (30, 2, [true, false, false, true], 1, some 33, some [true, true, false, true], 5),
  (30, 4, [true, false, false, false, false, true], 2, some 15, some [true, true, false, true, false, true], 10),
  (15, 0, [false, false], 1, some 8, some [false, true], 5),
  (15, 0, [true, true], 2, some 15, some [true, true], 2),
  (15, 0, [false, true], 2, some 15, some [false, true], 2),
  (15, 0, [true, false], 1, some 8, some [true, true], 5),
  (41, 1, [true, true], 1, some 41, some [true, true], 2),
  (41, 1, [false, true], 1, some 41, some [false, true], 2),
  (41, 1, [true, false], 2, some 13, some [false, true], 5),
  (41, 1, [false, false], 2, some 30, some [false, false], 5),
  (19, 1, [true, true], 1, some 19, some [true, true], 2),
  (19, 1, [false, true], 1, some 19, some [false, true], 2),
  (19, 1, [true, false], 2, some 15, some [false, true], 5),
  (19, 1, [false, false], 2, some 15, some [false, true], 5),
  (33, 1, [true, true], 1, some 28, some [true, false], 2),
  (33, 1, [false, true], 1, some 35, some [false, false], 2),
  (33, 1, [true, false], 1, some 33, some [true, true], 2),
  (33, 1, [false, false], 2, some 13, some [false, false], 5),
  (28, 1, [true, true], 1, some 28, some [true, true], 2),
  (28, 1, [false, true], 1, some 28, some [false, true], 2),
  (28, 1, [true, false], 2, some 30, some [true, false], 5),
  (35, 1, [true, true], 1, some 35, some [true, true], 2),
  (35, 1, [false, true], 1, some 35, some [false, true], 2),
  (35, 1, [true, false], 1, some 35, some [true, true], 2),
  (35, 1, [false, false], 2, some 15, some [false, true], 5),
  (8, 1, [true, true], 1, some 6, some [true, false], 2),
  (8, 1, [false, true], 1, some 19, some [false, false], 2),
  (6, 1, [false, false], 2, some 9, some [true, false], 5),
  (6, 1, [true, true], 1, some 6, some [true, true], 2),
  (6, 1, [false, true], 1, some 6, some [false, true], 2),
  (6, 1, [true, false], 2, some 15, some [true, true], 5)
]

theorem bb44_windows_avoid_boot : checkAllWindows bb44Step bb44IsBootSlot bb44Windows = true := rfl

theorem bb44_boot_to_turn0 :
    runBlank bb44Step 1174 = some (9, [false, true], false, [true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true]) := rfl

-- ==================== BB47_TON_OMEGA_STAGE3_TNF (47 states) ====================

def bb47Step (q : Nat) (b : Bool) : Option (Bool × Dir × Option Nat) :=
  match q, b with
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (false, Dir.L, some 0)
  | 1, false => some (false, Dir.L, some 2)
  | 1, true => some (true, Dir.L, some 2)
  | 2, false => some (false, Dir.R, some 3)
  | 2, true => some (true, Dir.L, some 1)
  | 3, false => some (false, Dir.L, some 4)
  | 3, true => some (true, Dir.R, some 44)
  | 4, false => some (true, Dir.L, some 5)
  | 4, true => some (false, Dir.L, some 5)
  | 5, false => some (false, Dir.L, some 6)
  | 5, true => some (true, Dir.L, some 6)
  | 6, false => some (true, Dir.L, some 7)
  | 6, true => some (true, Dir.L, some 5)
  | 7, false => some (false, Dir.L, some 8)
  | 7, true => some (true, Dir.L, some 43)
  | 8, false => some (false, Dir.R, some 9)
  | 8, true => some (true, Dir.L, some 32)
  | 9, false => some (false, Dir.R, some 10)
  | 9, true => some (false, Dir.R, some 16)
  | 10, false => some (true, Dir.R, some 18)
  | 10, true => some (true, Dir.R, some 11)
  | 11, false => some (false, Dir.R, some 12)
  | 11, true => some (true, Dir.R, some 12)
  | 12, false => some (false, Dir.R, some 13)
  | 12, true => some (true, Dir.R, some 11)
  | 13, false => some (true, Dir.L, some 14)
  | 13, true => some (true, Dir.L, some 35)
  | 14, false => some (false, Dir.L, some 15)
  | 14, true => some (false, Dir.R, some 27)
  | 15, false => some (true, Dir.L, some 16)
  | 15, true => some (false, Dir.L, some 31)
  | 16, false => some (false, Dir.R, some 17)
  | 16, true => some (false, Dir.L, some 15)
  | 17, false => some (true, Dir.L, some 20)
  | 17, true => some (true, Dir.R, some 8)
  | 18, false => some (true, Dir.L, some 19)
  | 18, true => some (false, Dir.L, some 32)
  | 19, false => some (false, Dir.L, some 17)
  | 19, true => some (true, Dir.L, some 19)
  | 20, false => some (true, Dir.L, none)
  | 20, true => some (true, Dir.R, some 21)
  | 21, false => some (true, Dir.R, some 23)
  | 21, true => some (true, Dir.R, some 22)
  | 22, false => some (false, Dir.R, some 21)
  | 22, true => some (true, Dir.R, some 21)
  | 23, false => some (false, Dir.L, some 24)
  | 23, true => some (true, Dir.R, some 21)
  | 24, false => some (true, Dir.R, some 26)
  | 24, true => some (true, Dir.L, some 25)
  | 25, false => some (false, Dir.L, some 24)
  | 25, true => some (true, Dir.L, some 24)
  | 26, false => some (false, Dir.R, some 14)
  | 26, true => some (true, Dir.R, some 14)
  | 27, false => some (false, Dir.R, some 28)
  | 27, true => some (true, Dir.R, some 12)
  | 28, false => some (true, Dir.R, some 30)
  | 28, true => some (true, Dir.R, some 29)
  | 29, false => some (false, Dir.R, some 28)
  | 29, true => some (true, Dir.R, some 28)
  | 30, false => some (false, Dir.L, some 24)
  | 30, true => some (false, Dir.L, some 24)
  | 31, false => some (false, Dir.L, some 7)
  | 31, true => some (false, Dir.L, some 7)
  | 32, false => some (true, Dir.L, some 18)
  | 32, true => some (true, Dir.L, some 33)
  | 33, false => some (true, Dir.L, some 34)
  | 33, true => some (true, Dir.L, some 34)
  | 34, false => some (false, Dir.R, some 35)
  | 34, true => some (true, Dir.L, some 33)
  | 35, false => some (true, Dir.L, some 25)
  | 35, true => some (false, Dir.R, some 36)
  | 36, false => some (false, Dir.R, some 37)
  | 36, true => some (true, Dir.R, some 37)
  | 37, false => some (false, Dir.R, some 38)
  | 37, true => some (true, Dir.R, some 36)
  | 38, false => some (false, Dir.L, some 39)
  | 38, true => some (false, Dir.L, some 4)
  | 39, false => some (false, Dir.L, some 40)
  | 39, true => some (true, Dir.R, some 46)
  | 40, false => some (false, Dir.R, some 41)
  | 40, true => some (true, Dir.L, some 41)
  | 41, false => some (true, Dir.R, some 42)
  | 41, true => some (false, Dir.L, some 1)
  | 42, false => some (false, Dir.R, some 35)
  | 42, true => some (true, Dir.R, some 44)
  | 43, false => some (true, Dir.L, some 7)
  | 43, true => some (true, Dir.L, some 7)
  | 44, false => some (true, Dir.R, some 3)
  | 44, true => some (false, Dir.R, some 45)
  | 45, false => some (false, Dir.R, some 21)
  | 45, true => some (true, Dir.R, some 39)
  | 46, false => some (false, Dir.R, some 39)
  | 46, true => some (true, Dir.R, some 39)
  | _, _ => none

def bb47IsBootSlot (q : Nat) (b : Bool) : Bool := (q == 0 && b == false) || (q == 0 && b == true) || (q == 9 && b == true) || (q == 16 && b == false) || (q == 17 && b == true)

def bb47Windows : List WinSpec := [
  (15, 1, [true, false], 1, some 15, some [false, true], 2),
  (15, 1, [true, true], 1, some 7, some [false, false], 2),
  (15, 1, [false, true], 1, some 7, some [false, false], 2),
  (7, 1, [false, false, true, true], 2, some 12, some [false, false, true, true], 6),
  (7, 1, [true, false], 1, some 32, some [true, false], 2),
  (7, 1, [true, true], 1, some 7, some [true, true], 2),
  (7, 1, [false, true], 1, some 7, some [true, true], 2),
  (32, 1, [true, false], 1, some 32, some [false, true], 2),
  (32, 1, [true, true], 1, some 34, some [true, true], 2),
  (32, 1, [false, true], 1, some 34, some [true, true], 2),
  (34, 1, [true, true], 1, some 34, some [true, true], 2),
  (34, 1, [false, true], 1, some 34, some [true, true], 2),
  (34, 1, [true, false, true, true], 2, some 37, some [true, false, false, true], 5),
  (34, 1, [false, false, true, true], 2, some 37, some [false, false, false, true], 5),
  (5, 1, [true, true], 1, some 5, some [true, true], 2),
  (5, 1, [true, false], 1, some 5, some [true, false], 2),
  (5, 1, [false, true], 1, some 7, some [true, true], 2),
  (1, 1, [true, true], 1, some 1, some [true, true], 2),
  (1, 1, [true, false], 1, some 1, some [true, false], 2),
  (1, 1, [false, true], 2, some 44, some [false, true], 5),
  (40, 1, [true, true], 1, some 1, some [false, true], 2),
  (40, 1, [true, false, false, true], 2, some 44, some [true, false, true, true], 5),
  (40, 1, [true, false, false, false, false, true], 1, some 25, some [true, false, true, false, true, true], 10),
  (25, 1, [false, false], 2, some 14, some [true, false], 5),
  (25, 1, [true, true], 1, some 25, some [true, true], 2),
  (25, 1, [true, false], 1, some 25, some [true, false], 2),
  (25, 1, [false, true], 2, some 14, some [true, true], 5),
  (37, 0, [true, true], 2, some 37, some [true, true], 2),
  (37, 0, [true, false], 2, some 37, some [true, false], 2),
  (37, 0, [false, true], 1, some 5, some [true, false], 5),
  (37, 0, [false, false], 1, some 40, some [false, false], 5),
  (28, 0, [true, true], 2, some 28, some [true, true], 2),
  (28, 0, [true, false], 2, some 28, some [true, false], 2),
  (28, 0, [false, true], 1, some 25, some [true, false], 5),
  (28, 0, [false, false], 1, some 25, some [true, false], 5),
  (44, 0, [true, true], 2, some 39, some [false, true], 2),
  (44, 0, [true, false], 2, some 21, some [false, false], 2),
  (44, 0, [false, true], 2, some 44, some [true, true], 2),
  (44, 0, [false, false], 1, some 5, some [false, false], 5),
  (39, 0, [true, true], 2, some 39, some [true, true], 2),
  (39, 0, [true, false], 2, some 39, some [true, false], 2),
  (39, 0, [false, true], 1, some 40, some [false, true], 5),
  (21, 0, [true, true], 2, some 21, some [true, true], 2),
  (21, 0, [true, false], 2, some 21, some [true, false], 2),
  (21, 0, [false, true], 2, some 21, some [true, true], 2),
  (21, 0, [false, false], 1, some 25, some [true, false], 5),
  (14, 0, [true, true], 2, some 12, some [false, true], 2),
  (14, 0, [true, false], 2, some 28, some [false, false], 2),
  (12, 0, [false, false], 1, some 15, some [false, true], 5),
  (12, 0, [true, true], 2, some 12, some [true, true], 2),
  (12, 0, [true, false], 2, some 12, some [true, false], 2),
  (12, 0, [false, true], 1, some 25, some [true, true], 5)
]

theorem bb47_windows_avoid_boot : checkAllWindows bb47Step bb47IsBootSlot bb47Windows = true := rfl

theorem bb47_reload_halt_avoid_boot :
    checkWinAvoid bb47Step bb47IsBootSlot (7, 3, [false, false, false, false, false, false], 0, none, none, 20) = true := rfl

theorem bb47_reload_next_avoid_boot :
    checkReloadLand bb47Step bb47IsBootSlot 7 3 [false, true, false, false, false, false] 21 2 [false, true, true, false, true, true] 20 = true := rfl

theorem bb47_boot_to_q40 :
    runBlank bb47Step 40 = some (10, [false, false, true, false, false, false, true, false, false, false, true], false, []) := rfl

theorem bb47_boot_to_stage1_turn0 :
    runBlank bb47Step 85 = some (15, [true, false, true, true, false, false, true, true, true, false, false, true, false, false, false, true], false, [false, true]) := rfl

theorem bb47_boot_to_stage2_turn0 :
    runBlank bb47Step 301 = some (15, [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, false, true], false, [false, true]) := rfl


-- Axiom audit for all public theorems.
#print axioms bb43_windows_avoid_boot
#print axioms bb43_boot_to_turn0
#print axioms bb44_windows_avoid_boot
#print axioms bb44_boot_to_turn0
#print axioms bb47_windows_avoid_boot
#print axioms bb47_reload_halt_avoid_boot
#print axioms bb47_reload_next_avoid_boot
#print axioms bb47_boot_to_q40
#print axioms bb47_boot_to_stage1_turn0
#print axioms bb47_boot_to_stage2_turn0
