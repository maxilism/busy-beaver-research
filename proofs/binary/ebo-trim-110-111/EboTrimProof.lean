-- maxilism | CC BY 4.0
/-
  EboTrimProof.lean — Pure Kernel-Checked Lean 4.36.0 Verification of Blank-Tape EBO-TRIM
  BB(110) and BB(111) Machines for Extended Buchholz Ordinal EBO = psi_0(I) = PTO(Delta^1_2-CA_0 + BI).

  Zero external imports. Zero `sorry`. Zero `native_decide`. Pure kernel reduction (`rfl`).
  Pairs directly with `EboBin.lean` (`ebo_bin_order_iso`, `ebo_bin_injective`,
  `ebo_bin_balanced`, `zero_uM_lockstep_compare`).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

inductive Dir where
  | L : Dir
  | R : Dir
deriving DecidableEq, Repr

abbrev StepFn := Nat → Bool → Option (Bool × Dir × Option Nat)
abbrev BootPred := Nat → Bool → Bool

def checkTotal (step : StepFn) : Nat → Bool
  | 0 => true
  | n + 1 =>
    match step n false, step n true with
    | some _, some _ => checkTotal step n
    | _, _ => false

def countHalts (step : StepFn) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let h0 := match step n false with | some (_, _, none) => 1 | _ => 0
    let h1 := match step n true  with | some (_, _, none) => 1 | _ => 0
    h0 + h1 + countHalts step n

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

def runLoopPred (step : StepFn) (allow : BootPred) : Nat → Nat → List Bool → Bool → List Bool →
    Option (Nat × List Bool × Bool × List Bool)
  | 0, q, l, c, r => some (q, l, c, r)
  | n + 1, q, l, c, r =>
    if !allow q c then none
    else
      match step q c with
      | none => none
      | some (_, _, none) => none
      | some (w, d, some nq) =>
        let (l', c', r') := moveZip l w r d
        runLoopPred step allow n nq l' c' r'

def runBlankOnly (step : StepFn) (isBoot : BootPred) (n : Nat) :
    Option (Nat × List Bool × Bool × List Bool) :=
  runLoopPred step isBoot n 0 [] false []

def runBlankAfter (step : StepFn) (isAvoid : BootPred) (nBoot nCore : Nat) :
    Option (Nat × List Bool × Bool × List Bool) :=
  match runLoopPred step (fun _ _ => true) nBoot 0 [] false [] with
  | none => none
  | some (q, l, c, r) => runLoopPred step (fun qq bb => !isAvoid qq bb) nCore q l c r

abbrev WinSpec := Nat × Nat × List Bool × Nat × Option Nat × Option (List Bool) × Nat

def listGet : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: rest, k + 1 => listGet rest k

def listSet : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: rest, 0, v => v :: rest
  | x :: rest, k + 1, v => x :: listSet rest k v

def evalWinAvoid (step : StepFn) (isAvoid : BootPred) (len : Nat) :
    Nat → Nat → Nat → List Bool → Option (Nat × Option Nat × List Bool)
  | 0, _, _, _ => none
  | fuel + 1, q, h, bits =>
    let b := listGet bits h
    if isAvoid q b then none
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
            else evalWinAvoid step isAvoid len fuel nq (h - 1) bits'
          | Dir.R =>
            if h + 1 == len then some (2, some nq, bits')
            else evalWinAvoid step isAvoid len fuel nq (h + 1) bits'

def checkWinAvoid (step : StepFn) (isAvoid : BootPred) (ws : WinSpec) : Bool :=
  let (sq, sh, inBits, outCode, endQ, wantBits, lim) := ws
  match evalWinAvoid step isAvoid inBits.length lim sq sh inBits with
  | none => false
  | some (oc, eq, outBits) =>
    if oc != outCode then false
    else if eq != endQ then false
    else match wantBits with
      | none => true
      | some wb => outBits == wb

-- =============================================================================
-- BB110_OCOOOCOO: BB(110) EBO-TRIM (core=107, +3 boot -> OCOOOCOO = D(0, W_{W_{eps_0}}) = step(psi_0(W_{W_{W_1}}), 2))
-- =============================================================================
def BB110_OCOOOCOO_step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (false, Dir.L, some 2)
  | 1, false => some (true, Dir.R, some 2)
  | 1, true => some (true, Dir.R, some 50)
  | 2, false => some (true, Dir.L, some 3)
  | 2, true => some (false, Dir.L, some 4)
  | 3, false => some (false, Dir.L, some 1)
  | 3, true => some (false, Dir.L, some 0)
  | 4, false => some (true, Dir.R, some 6)
  | 4, true => some (true, Dir.R, some 5)
  | 5, false => some (true, Dir.R, some 4)
  | 5, true => some (false, Dir.L, some 82)
  | 6, false => some (false, Dir.L, some 7)
  | 6, true => some (false, Dir.R, some 4)
  | 7, false => some (false, Dir.R, some 22)
  | 7, true => some (false, Dir.L, some 8)
  | 8, false => some (false, Dir.L, some 9)
  | 8, true => some (true, Dir.L, some 9)
  | 9, false => some (true, Dir.R, some 10)
  | 9, true => some (true, Dir.L, some 8)
  | 10, false => some (true, Dir.L, some 11)
  | 10, true => some (true, Dir.L, some 7)
  | 11, false => some (false, Dir.R, some 13)
  | 11, true => some (true, Dir.R, some 12)
  | 12, false => some (false, Dir.R, some 11)
  | 12, true => some (true, Dir.R, some 11)
  | 13, false => some (true, Dir.L, some 14)
  | 13, true => some (true, Dir.R, some 11)
  | 14, false => some (true, Dir.L, some 15)
  | 14, true => some (true, Dir.R, some 19)
  | 15, false => some (false, Dir.L, some 16)
  | 15, true => some (false, Dir.L, some 7)
  | 16, false => some (false, Dir.R, some 81)
  | 16, true => some (false, Dir.L, some 17)
  | 17, false => some (false, Dir.L, some 18)
  | 17, true => some (true, Dir.L, some 18)
  | 18, false => some (true, Dir.R, some 19)
  | 18, true => some (true, Dir.L, some 17)
  | 19, false => some (false, Dir.R, some 20)
  | 19, true => some (true, Dir.L, some 16)
  | 20, false => some (false, Dir.R, some 21)
  | 20, true => some (true, Dir.R, some 21)
  | 21, false => some (false, Dir.L, some 14)
  | 21, true => some (true, Dir.R, some 20)
  | 22, false => some (false, Dir.R, some 23)
  | 22, true => some (true, Dir.R, some 23)
  | 23, false => some (true, Dir.R, some 24)
  | 23, true => some (true, Dir.R, some 22)
  | 24, false => some (false, Dir.L, some 25)
  | 24, true => some (false, Dir.R, some 87)
  | 25, false => some (true, Dir.R, some 45)
  | 25, true => some (false, Dir.L, some 26)
  | 26, false => some (false, Dir.L, some 28)
  | 26, true => some (true, Dir.L, some 27)
  | 27, false => some (true, Dir.L, some 62)
  | 27, true => some (true, Dir.L, some 26)
  | 28, false => some (false, Dir.L, some 29)
  | 28, true => some (true, Dir.L, some 26)
  | 29, false => some (false, Dir.R, some 30)
  | 29, true => some (true, Dir.R, some 29)
  | 30, false => some (true, Dir.L, some 31)
  | 30, true => some (false, Dir.L, some 78)
  | 31, false => some (false, Dir.L, some 32)
  | 31, true => some (false, Dir.L, some 54)
  | 32, false => some (false, Dir.R, some 33)
  | 32, true => some (false, Dir.L, some 29)
  | 33, false => some (true, Dir.L, some 34)
  | 33, true => some (true, Dir.L, some 36)
  | 34, false => some (false, Dir.R, some 35)
  | 34, true => some (false, Dir.R, some 33)
  | 35, false => some (false, Dir.R, none)
  | 35, true => some (false, Dir.R, some 34)
  | 36, false => some (true, Dir.R, some 37)
  | 36, true => some (false, Dir.R, some 38)
  | 37, false => some (false, Dir.L, some 85)
  | 37, true => some (true, Dir.R, some 36)
  | 38, false => some (true, Dir.L, some 36)
  | 38, true => some (false, Dir.L, some 39)
  | 39, false => some (false, Dir.L, some 40)
  | 39, true => some (false, Dir.L, some 41)
  | 40, false => some (false, Dir.L, some 75)
  | 40, true => some (true, Dir.L, some 39)
  | 41, false => some (false, Dir.L, some 42)
  | 41, true => some (true, Dir.L, some 66)
  | 42, false => some (false, Dir.L, some 43)
  | 42, true => some (true, Dir.L, some 41)
  | 43, false => some (false, Dir.R, some 44)
  | 43, true => some (true, Dir.L, some 50)
  | 44, false => some (false, Dir.R, some 45)
  | 44, true => some (true, Dir.R, some 99)
  | 45, false => some (false, Dir.R, some 46)
  | 45, true => some (false, Dir.L, some 30)
  | 46, false => some (true, Dir.R, some 47)
  | 46, true => some (false, Dir.R, some 100)
  | 47, false => some (false, Dir.R, some 101)
  | 47, true => some (true, Dir.R, some 48)
  | 48, false => some (false, Dir.R, some 49)
  | 48, true => some (true, Dir.R, some 72)
  | 49, false => some (false, Dir.R, some 36)
  | 49, true => some (true, Dir.L, some 74)
  | 50, false => some (false, Dir.R, some 51)
  | 50, true => some (false, Dir.R, some 1)
  | 51, false => some (false, Dir.R, some 52)
  | 51, true => some (true, Dir.R, some 75)
  | 52, false => some (true, Dir.R, some 53)
  | 52, true => some (true, Dir.R, some 78)
  | 53, false => some (false, Dir.L, some 45)
  | 53, true => some (false, Dir.R, some 52)
  | 54, false => some (false, Dir.L, some 55)
  | 54, true => some (true, Dir.L, some 55)
  | 55, false => some (false, Dir.L, some 56)
  | 55, true => some (true, Dir.L, some 54)
  | 56, false => some (false, Dir.L, some 107)
  | 56, true => some (true, Dir.L, some 57)
  | 57, false => some (true, Dir.L, some 58)
  | 57, true => some (true, Dir.L, some 56)
  | 58, false => some (false, Dir.L, some 59)
  | 58, true => some (true, Dir.L, some 80)
  | 59, false => some (false, Dir.R, some 60)
  | 59, true => some (true, Dir.L, some 79)
  | 60, false => some (true, Dir.L, some 59)
  | 60, true => some (false, Dir.R, some 61)
  | 61, false => some (false, Dir.R, some 27)
  | 61, true => some (false, Dir.R, some 60)
  | 62, false => some (false, Dir.R, some 63)
  | 62, true => some (true, Dir.R, some 25)
  | 63, false => some (false, Dir.R, some 64)
  | 63, true => some (true, Dir.R, some 64)
  | 64, false => some (true, Dir.R, some 65)
  | 64, true => some (true, Dir.R, some 63)
  | 65, false => some (false, Dir.L, some 7)
  | 65, true => some (false, Dir.L, some 64)
  | 66, false => some (false, Dir.L, some 41)
  | 66, true => some (false, Dir.L, some 67)
  | 67, false => some (false, Dir.L, some 68)
  | 67, true => some (true, Dir.L, some 71)
  | 68, false => some (false, Dir.L, some 69)
  | 68, true => some (true, Dir.L, some 67)
  | 69, false => some (false, Dir.R, some 70)
  | 69, true => some (true, Dir.R, some 75)
  | 70, false => some (false, Dir.R, some 5)
  | 70, true => some (true, Dir.L, some 86)
  | 71, false => some (false, Dir.L, some 67)
  | 71, true => some (true, Dir.R, some 72)
  | 72, false => some (true, Dir.R, some 48)
  | 72, true => some (true, Dir.R, some 73)
  | 73, false => some (true, Dir.R, some 49)
  | 73, true => some (true, Dir.R, some 77)
  | 74, false => some (true, Dir.R, some 76)
  | 74, true => some (false, Dir.R, some 72)
  | 75, false => some (false, Dir.R, some 77)
  | 75, true => some (true, Dir.L, some 40)
  | 76, false => some (true, Dir.R, some 16)
  | 76, true => some (false, Dir.R, some 48)
  | 77, false => some (false, Dir.R, some 73)
  | 77, true => some (false, Dir.L, some 70)
  | 78, false => some (true, Dir.R, some 52)
  | 78, true => some (false, Dir.L, some 93)
  | 79, false => some (false, Dir.L, some 80)
  | 79, true => some (true, Dir.L, some 80)
  | 80, false => some (false, Dir.R, some 16)
  | 80, true => some (true, Dir.L, some 79)
  | 81, false => some (true, Dir.R, some 87)
  | 81, true => some (true, Dir.R, some 5)
  | 82, false => some (false, Dir.L, some 84)
  | 82, true => some (true, Dir.R, some 83)
  | 83, false => some (false, Dir.R, some 82)
  | 83, true => some (true, Dir.R, some 82)
  | 84, false => some (false, Dir.R, some 32)
  | 84, true => some (false, Dir.L, some 74)
  | 85, false => some (true, Dir.R, some 77)
  | 85, true => some (false, Dir.L, some 86)
  | 86, false => some (true, Dir.L, some 70)
  | 86, true => some (true, Dir.L, some 85)
  | 87, false => some (true, Dir.R, some 89)
  | 87, true => some (true, Dir.R, some 88)
  | 88, false => some (false, Dir.R, some 87)
  | 88, true => some (true, Dir.R, some 87)
  | 89, false => some (true, Dir.L, some 91)
  | 89, true => some (true, Dir.L, some 90)
  | 90, false => some (true, Dir.L, some 30)
  | 90, true => some (false, Dir.L, some 15)
  | 91, false => some (false, Dir.L, some 27)
  | 91, true => some (true, Dir.L, some 92)
  | 92, false => some (false, Dir.L, some 91)
  | 92, true => some (true, Dir.L, some 91)
  | 93, false => some (false, Dir.L, some 94)
  | 93, true => some (true, Dir.L, some 93)
  | 94, false => some (false, Dir.L, some 95)
  | 94, true => some (true, Dir.L, some 93)
  | 95, false => some (false, Dir.L, some 106)
  | 95, true => some (true, Dir.L, some 96)
  | 96, false => some (true, Dir.L, some 97)
  | 96, true => some (true, Dir.L, some 95)
  | 97, false => some (false, Dir.L, some 98)
  | 97, true => some (true, Dir.L, some 98)
  | 98, false => some (false, Dir.R, some 43)
  | 98, true => some (false, Dir.R, some 108)
  | 99, false => some (false, Dir.R, some 44)
  | 99, true => some (true, Dir.R, some 44)
  | 100, false => some (true, Dir.R, some 46)
  | 100, true => some (false, Dir.L, some 25)
  | 101, false => some (true, Dir.R, some 49)
  | 101, true => some (false, Dir.R, some 109)
  | 102, false => some (true, Dir.L, some 90)
  | 102, true => some (false, Dir.L, some 90)
  | 103, false => some (false, Dir.R, some 102)
  | 103, true => some (true, Dir.R, some 104)
  | 104, false => some (false, Dir.R, some 103)
  | 104, true => some (true, Dir.R, some 103)
  | 105, false => some (false, Dir.R, some 104)
  | 105, true => some (true, Dir.R, some 108)
  | 106, false => some (true, Dir.R, some 43)
  | 106, true => some (true, Dir.L, some 95)
  | 107, false => some (true, Dir.L, some 97)
  | 107, true => some (true, Dir.L, some 56)
  | 108, false => some (false, Dir.R, some 105)
  | 108, true => some (true, Dir.R, some 105)
  | 109, false => some (true, Dir.R, some 101)
  | 109, true => some (false, Dir.L, some 46)
  | _, _ => none

def BB110_OCOOOCOO_isAvoid : BootPred
  | 0, false => true
  | 0, true => true
  | 1, false => true
  | 2, false => true
  | 2, true => true
  | 3, false => true
  | 3, true => true
  | _, _ => false

def BB110_OCOOOCOO_isBoot : BootPred
  | 0, false => true
  | 0, true => true
  | 1, false => true
  | 2, false => true
  | 2, true => true
  | 3, false => true
  | 3, true => true
  | _, _ => false

theorem BB110_OCOOOCOO_canonical_1RB : BB110_OCOOOCOO_step 0 false = some (true, Dir.R, some 1) := rfl
theorem BB110_OCOOOCOO_total : checkTotal BB110_OCOOOCOO_step 110 = true := rfl
theorem BB110_OCOOOCOO_unique_halt : countHalts BB110_OCOOOCOO_step 110 = 1 := rfl
theorem BB110_OCOOOCOO_halt_slot : BB110_OCOOOCOO_step 35 false = some (false, Dir.R, none) := rfl

def BB110_OCOOOCOO_wins_0 : List WinSpec := [
  (34, 0, [false, false], 0, none, some [false, false], 2),
  (34, 0, [false, true], 2, some 34, some [false, false], 2),
  (34, 0, [true, true], 2, some 36, some [true, true], 4),
  (34, 0, [true, false], 2, some 34, some [false, false], 4),
  (36, 0, [false, false], 1, some 86, some [false, false], 3),
  (36, 0, [false, true], 2, some 36, some [true, true], 2),
  (36, 0, [true, true], 1, some 40, some [false, false], 3),
  (36, 0, [true, false], 2, some 36, some [true, true], 4),
  (40, 1, [false, false], 2, some 73, some [false, false], 3),
  (40, 1, [false, true], 1, some 40, some [false, true], 2),
  (40, 1, [true, true], 1, some 41, some [false, true], 2),
  (40, 1, [true, false], 1, some 40, some [true, false], 2),
  (41, 1, [false, true], 1, some 41, some [false, true], 2),
  (41, 1, [true, true], 1, some 67, some [false, true], 2),
  (41, 1, [true, false], 1, some 41, some [true, false], 2),
  (67, 1, [false, true], 1, some 67, some [false, true], 2),
  (67, 1, [true, true], 2, some 73, some [true, true], 3),
  (67, 1, [true, false], 1, some 67, some [true, false], 2),
  (73, 0, [false, false], 2, some 36, some [true, false], 2),
  (73, 0, [false, true], 2, some 73, some [false, true], 4),
  (73, 0, [true, false], 2, some 73, some [true, false], 2),
  (4, 0, [false, false], 1, some 8, some [false, false], 3),
  (4, 0, [false, true], 2, some 4, some [true, false], 2),
  (4, 0, [true, false], 2, some 4, some [true, true], 2),
  (48, 0, [false, false], 2, some 36, some [false, false], 2),
  (48, 0, [false, true], 2, some 48, some [true, false], 4),
  (48, 0, [true, false], 2, some 48, some [true, true], 2),
  (52, 0, [false, true], 2, some 52, some [true, false], 2),
  (52, 0, [true, false], 2, some 52, some [true, true], 2),
  (86, 1, [false, true], 1, some 86, some [true, false], 4),
  (86, 1, [true, true], 1, some 86, some [false, true], 2),
  (86, 1, [true, false], 1, some 86, some [true, true], 2),
  (87, 0, [false, true], 1, some 15, some [false, true], 3),
  (87, 0, [true, true], 2, some 87, some [true, true], 2),
  (87, 0, [true, false], 2, some 87, some [true, false], 2),
]
theorem BB110_OCOOOCOO_wins_0_ok : (BB110_OCOOOCOO_wins_0).all (checkWinAvoid BB110_OCOOOCOO_step BB110_OCOOOCOO_isAvoid) = true := rfl

def BB110_OCOOOCOO_wins_1 : List WinSpec := [
  (87, 0, [false, false], 1, some 92, some [true, true], 3),
  (87, 0, [true, true], 2, some 87, some [true, true], 2),
  (87, 0, [true, false], 2, some 87, some [true, false], 2),
  (93, 1, [false, false], 1, some 95, some [false, false], 2),
  (93, 1, [true, true], 1, some 93, some [true, true], 2),
  (93, 1, [true, false], 1, some 93, some [true, false], 2),
  (95, 1, [false, false], 2, some 44, some [true, false], 3),
  (95, 1, [true, true], 1, some 95, some [true, true], 2),
  (95, 1, [true, false], 1, some 95, some [true, false], 2),
  (54, 1, [false, false], 1, some 56, some [false, false], 2),
  (54, 1, [true, true], 1, some 54, some [true, true], 2),
  (54, 1, [true, false], 1, some 54, some [true, false], 2),
  (56, 1, [true, true], 1, some 56, some [true, true], 2),
  (56, 1, [true, false], 1, some 56, some [true, false], 2),
  (105, 0, [false, false], 2, some 103, some [false, false], 2),
  (105, 0, [true, true], 2, some 105, some [true, true], 2),
  (105, 0, [true, false], 2, some 105, some [true, false], 2),
  (103, 0, [true, true], 2, some 103, some [true, true], 2),
  (103, 0, [true, false], 2, some 103, some [true, false], 2),
  (44, 0, [false, false], 2, some 46, some [false, false], 2),
  (44, 0, [true, true], 2, some 44, some [true, true], 2),
  (44, 0, [true, false], 2, some 44, some [true, false], 2),
  (46, 0, [false, false], 2, some 101, some [true, false], 2),
  (46, 0, [true, true], 2, some 46, some [true, false], 4),
  (46, 0, [true, false], 2, some 46, some [false, true], 2),
  (101, 0, [false, false], 2, some 36, some [true, false], 2),
  (101, 0, [true, true], 2, some 101, some [true, false], 4),
  (101, 0, [true, false], 2, some 101, some [false, true], 2),
  (61, 0, [false, false], 2, some 64, some [false, true], 4),
  (61, 0, [true, true], 2, some 61, some [false, false], 2),
  (61, 0, [true, false], 2, some 61, some [false, false], 4),
  (64, 0, [false, false], 1, some 8, some [false, false], 3),
  (64, 0, [false, true], 2, some 64, some [true, false], 4),
  (64, 0, [true, true], 2, some 64, some [true, true], 2),
  (64, 0, [true, false], 2, some 64, some [true, false], 2),
]
theorem BB110_OCOOOCOO_wins_1_ok : (BB110_OCOOOCOO_wins_1).all (checkWinAvoid BB110_OCOOOCOO_step BB110_OCOOOCOO_isAvoid) = true := rfl

def BB110_OCOOOCOO_wins_2 : List WinSpec := [
  (79, 1, [true, true], 1, some 79, some [true, true], 2),
  (79, 1, [true, false], 1, some 79, some [true, false], 2),
  (82, 0, [true, true], 2, some 82, some [true, true], 2),
  (82, 0, [true, false], 2, some 82, some [true, false], 2),
  (15, 1, [false, true], 2, some 23, some [false, false], 3),
  (15, 1, [true, true], 1, some 8, some [false, false], 2),
  (15, 1, [true, false], 1, some 17, some [false, false], 2),
  (8, 1, [false, false], 2, some 11, some [true, true], 5),
  (8, 1, [false, true], 1, some 8, some [false, true], 4),
  (8, 1, [true, true], 1, some 8, some [true, true], 2),
  (8, 1, [true, false], 1, some 8, some [true, false], 2),
  (11, 0, [false, false], 1, some 15, some [true, true], 3),
  (11, 0, [false, true], 2, some 11, some [false, true], 2),
  (11, 0, [true, true], 2, some 11, some [true, true], 2),
  (11, 0, [true, false], 2, some 11, some [true, false], 2),
  (17, 1, [false, false], 2, some 20, some [true, false], 3),
  (17, 1, [false, true], 1, some 17, some [false, true], 4),
  (17, 1, [true, true], 1, some 17, some [true, true], 2),
  (17, 1, [true, false], 1, some 17, some [true, false], 2),
  (20, 0, [false, false], 1, some 15, some [true, false], 3),
  (20, 0, [false, true], 2, some 20, some [false, true], 2),
  (20, 0, [true, true], 2, some 20, some [true, true], 2),
  (20, 0, [true, false], 2, some 20, some [true, false], 4),
  (23, 0, [false, false], 1, some 26, some [false, false], 3),
  (23, 0, [false, true], 2, some 87, some [true, false], 2),
  (23, 0, [true, true], 2, some 23, some [true, true], 2),
  (23, 0, [true, false], 2, some 23, some [true, false], 2),
  (26, 1, [false, false], 1, some 29, some [false, false], 2),
  (26, 1, [true, true], 1, some 26, some [true, true], 2),
  (26, 1, [true, false], 1, some 26, some [true, false], 2),
  (92, 1, [false, false], 1, some 27, some [false, false], 2),
  (92, 1, [true, true], 1, some 92, some [true, true], 2),
  (92, 1, [true, false], 1, some 92, some [true, false], 2),
  (27, 1, [false, false], 2, some 64, some [false, true], 3),
  (27, 1, [true, true], 1, some 27, some [true, true], 2),
]
theorem BB110_OCOOOCOO_wins_2_ok : (BB110_OCOOOCOO_wins_2).all (checkWinAvoid BB110_OCOOOCOO_step BB110_OCOOOCOO_isAvoid) = true := rfl

def BB110_OCOOOCOO_wins_3 : List WinSpec := [
  (27, 1, [true, false], 1, some 27, some [true, false], 4),
  (41, 3, [false, true, false, false], 2, some 73, some [false, true, false, false], 7),
  (41, 3, [true, true, false, false], 2, some 52, some [false, true, false, false], 7),
  (67, 3, [false, false, false, false], 2, some 4, some [false, false, false, true], 5),
  (67, 3, [false, true, false, false], 2, some 73, some [false, true, false, false], 5),
  (67, 3, [true, true, false, false], 2, some 73, some [true, true, false, false], 5),
  (86, 3, [false, false, false, false], 2, some 34, some [false, false, false, false], 9),
  (86, 3, [false, true, false, false], 2, some 87, some [true, true, false, true], 9),
  (29, 1, [false, false, false, false], 2, some 34, some [false, false, false, false], 11),
  (29, 1, [true, true, false, false], 1, some 29, some [false, false, true, true], 10),
  (29, 1, [true, false, false, false], 1, some 29, some [false, false, true, false], 4),
  (82, 2, [true, true, false, false], 2, some 36, some [false, true, false, false], 6),
  (79, 1, [false, false, true, true], 2, some 82, some [false, false, true, false], 7),
  (41, 3, [false, false, false, false, false, true], 2, some 48, some [false, false, false, false, true, true], 7),
  (56, 3, [false, false, false, true], 2, some 61, some [false, false, false, false], 9),
  (56, 3, [true, true, false, true], 1, some 79, some [true, true, true, true], 4),
  (56, 3, [true, false, false, true], 1, some 79, some [true, false, true, true], 4),
  (95, 3, [false, false, false, true], 2, some 44, some [false, false, true, true], 7),
  (95, 3, [true, true, false, true], 2, some 105, some [false, true, true, true], 7),
  (95, 3, [true, false, false, true], 2, some 105, some [false, false, true, true], 7),
  (56, 3, [true, true, false, false], 2, some 105, some [false, true, true, false], 7),
  (56, 3, [true, false, false, false], 2, some 105, some [false, false, true, false], 7),
  (52, 2, [true, true, false, false], 1, some 93, some [false, false, false, false], 5),
  (52, 2, [true, false, false, false], 1, some 54, some [false, true, false, false], 5),
  (103, 2, [true, true, false, false], 1, some 93, some [false, false, true, true], 5),
  (103, 2, [true, false, false, false], 1, some 54, some [false, true, true, true], 5),
  (103, 2, [true, true, false, true], 1, some 93, some [false, false, true, false], 5),
  (103, 2, [true, false, false, true], 1, some 54, some [false, true, true, false], 5),
]
theorem BB110_OCOOOCOO_wins_3_ok : (BB110_OCOOOCOO_wins_3).all (checkWinAvoid BB110_OCOOOCOO_step BB110_OCOOOCOO_isAvoid) = true := rfl

theorem BB110_OCOOOCOO_boot_strict_ok :
    runBlankOnly BB110_OCOOOCOO_step BB110_OCOOOCOO_isBoot 13 =
      some (4, [true], true, [false, true, false, false, true]) := rfl

-- Round 1 @ step 199: OCOOOCOO = D(0,W_{W_{D(0,W_{1})}})
theorem BB110_OCOOOCOO_round1_ok :
    runBlankAfter BB110_OCOOOCOO_step BB110_OCOOOCOO_isAvoid 13 186 =
      some (34, [], true, [true, true, true, true, false, true, true, true, true, true, true, true, false, true, true]) := rfl

-- Round 2 @ step 359: OCOOOCO = D(0,W_{W_{w}})
theorem BB110_OCOOOCOO_round2_ok :
    runBlankAfter BB110_OCOOOCOO_step BB110_OCOOOCOO_isAvoid 13 346 =
      some (34, [], true, [true, true, false, true, true, true, true, true, true, true, false, true, true]) := rfl

-- =============================================================================
-- BB111_OCOOOOOO: BB(111) EBO-TRIM (core=107, +4 boot -> OCOOOOOO = psi_0(W_{W_{W_{W_{W_1}}}}))
-- =============================================================================
def BB111_OCOOOOOO_step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.L, some 32)
  | 1, false => some (false, Dir.L, some 2)
  | 1, true => some (true, Dir.R, some 3)
  | 2, false => some (false, Dir.R, some 0)
  | 2, true => some (true, Dir.L, some 1)
  | 3, false => some (true, Dir.R, some 4)
  | 3, true => some (false, Dir.R, some 4)
  | 4, false => some (true, Dir.R, some 2)
  | 4, true => some (false, Dir.L, some 5)
  | 5, false => some (true, Dir.R, some 8)
  | 5, true => some (true, Dir.R, some 6)
  | 6, false => some (true, Dir.L, some 7)
  | 6, true => some (false, Dir.R, some 5)
  | 7, false => some (false, Dir.L, some 31)
  | 7, true => some (false, Dir.R, some 8)
  | 8, false => some (false, Dir.L, some 9)
  | 8, true => some (true, Dir.R, some 5)
  | 9, false => some (true, Dir.L, some 78)
  | 9, true => some (false, Dir.R, some 10)
  | 10, false => some (false, Dir.R, some 11)
  | 10, true => some (true, Dir.L, some 87)
  | 11, false => some (false, Dir.L, some 12)
  | 11, true => some (false, Dir.R, some 82)
  | 12, false => some (false, Dir.L, some 13)
  | 12, true => some (false, Dir.R, some 73)
  | 13, false => some (true, Dir.R, some 14)
  | 13, true => some (true, Dir.R, some 16)
  | 14, false => some (false, Dir.L, some 15)
  | 14, true => some (false, Dir.L, some 13)
  | 15, false => some (false, Dir.L, none)
  | 15, true => some (false, Dir.L, some 14)
  | 16, false => some (true, Dir.L, some 17)
  | 16, true => some (false, Dir.L, some 18)
  | 17, false => some (false, Dir.R, some 6)
  | 17, true => some (true, Dir.L, some 16)
  | 18, false => some (true, Dir.R, some 16)
  | 18, true => some (false, Dir.R, some 19)
  | 19, false => some (false, Dir.R, some 20)
  | 19, true => some (false, Dir.R, some 21)
  | 20, false => some (false, Dir.R, some 30)
  | 20, true => some (true, Dir.R, some 19)
  | 21, false => some (false, Dir.R, some 22)
  | 21, true => some (true, Dir.R, some 74)
  | 22, false => some (false, Dir.R, some 23)
  | 22, true => some (true, Dir.R, some 21)
  | 23, false => some (false, Dir.L, some 24)
  | 23, true => some (true, Dir.R, some 32)
  | 24, false => some (false, Dir.L, some 25)
  | 24, true => some (true, Dir.L, some 100)
  | 25, false => some (false, Dir.L, some 26)
  | 25, true => some (false, Dir.R, some 37)
  | 26, false => some (true, Dir.L, some 27)
  | 26, true => some (false, Dir.L, some 101)
  | 27, false => some (false, Dir.L, some 102)
  | 27, true => some (true, Dir.L, some 28)
  | 28, false => some (false, Dir.L, some 29)
  | 28, true => some (true, Dir.L, some 81)
  | 29, false => some (false, Dir.L, some 16)
  | 29, true => some (true, Dir.R, some 82)
  | 30, false => some (false, Dir.L, some 7)
  | 30, true => some (true, Dir.R, some 20)
  | 31, false => some (true, Dir.L, some 29)
  | 31, true => some (true, Dir.L, some 7)
  | 32, false => some (false, Dir.L, some 33)
  | 32, true => some (false, Dir.L, some 0)
  | 33, false => some (false, Dir.L, some 34)
  | 33, true => some (true, Dir.L, some 30)
  | 34, false => some (true, Dir.L, some 36)
  | 34, true => some (true, Dir.L, some 35)
  | 35, false => some (true, Dir.L, some 34)
  | 35, true => some (false, Dir.R, some 94)
  | 36, false => some (false, Dir.R, some 25)
  | 36, true => some (false, Dir.L, some 34)
  | 37, false => some (true, Dir.R, some 38)
  | 37, true => some (false, Dir.R, some 35)
  | 38, false => some (false, Dir.R, some 12)
  | 38, true => some (false, Dir.R, some 39)
  | 39, false => some (false, Dir.R, some 40)
  | 39, true => some (true, Dir.R, some 40)
  | 40, false => some (false, Dir.R, some 41)
  | 40, true => some (true, Dir.R, some 39)
  | 41, false => some (false, Dir.R, some 108)
  | 41, true => some (true, Dir.R, some 42)
  | 42, false => some (true, Dir.R, some 43)
  | 42, true => some (true, Dir.R, some 41)
  | 43, false => some (false, Dir.R, some 44)
  | 43, true => some (true, Dir.R, some 85)
  | 44, false => some (false, Dir.L, some 45)
  | 44, true => some (true, Dir.R, some 84)
  | 45, false => some (true, Dir.R, some 44)
  | 45, true => some (false, Dir.L, some 46)
  | 46, false => some (false, Dir.L, some 47)
  | 46, true => some (false, Dir.L, some 45)
  | 47, false => some (true, Dir.R, some 48)
  | 47, true => some (true, Dir.R, some 71)
  | 48, false => some (false, Dir.L, some 49)
  | 48, true => some (true, Dir.L, some 70)
  | 49, false => some (false, Dir.L, some 50)
  | 49, true => some (true, Dir.L, some 50)
  | 50, false => some (true, Dir.L, some 51)
  | 50, true => some (true, Dir.L, some 49)
  | 51, false => some (false, Dir.R, some 52)
  | 51, true => some (false, Dir.R, some 50)
  | 52, false => some (false, Dir.L, some 67)
  | 52, true => some (false, Dir.R, some 53)
  | 53, false => some (false, Dir.R, some 54)
  | 53, true => some (true, Dir.R, some 54)
  | 54, false => some (true, Dir.L, some 55)
  | 54, true => some (true, Dir.R, some 53)
  | 55, false => some (true, Dir.R, some 56)
  | 55, true => some (true, Dir.R, some 52)
  | 56, false => some (false, Dir.L, some 58)
  | 56, true => some (true, Dir.L, some 57)
  | 57, false => some (false, Dir.L, some 56)
  | 57, true => some (true, Dir.L, some 56)
  | 58, false => some (true, Dir.R, some 59)
  | 58, true => some (true, Dir.L, some 56)
  | 59, false => some (true, Dir.R, some 60)
  | 59, true => some (true, Dir.L, some 64)
  | 60, false => some (false, Dir.R, some 61)
  | 60, true => some (false, Dir.R, some 52)
  | 61, false => some (false, Dir.L, some 86)
  | 61, true => some (false, Dir.R, some 62)
  | 62, false => some (false, Dir.R, some 63)
  | 62, true => some (true, Dir.R, some 63)
  | 63, false => some (true, Dir.L, some 64)
  | 63, true => some (true, Dir.R, some 62)
  | 64, false => some (false, Dir.L, some 65)
  | 64, true => some (true, Dir.R, some 61)
  | 65, false => some (false, Dir.L, some 66)
  | 65, true => some (true, Dir.L, some 66)
  | 66, false => some (false, Dir.R, some 59)
  | 66, true => some (true, Dir.L, some 65)
  | 67, false => some (false, Dir.L, some 68)
  | 67, true => some (true, Dir.L, some 68)
  | 68, false => some (true, Dir.L, some 69)
  | 68, true => some (true, Dir.L, some 67)
  | 69, false => some (false, Dir.R, some 70)
  | 69, true => some (false, Dir.L, some 88)
  | 70, false => some (true, Dir.L, some 25)
  | 70, true => some (false, Dir.R, some 71)
  | 71, false => some (false, Dir.R, some 72)
  | 71, true => some (true, Dir.R, some 47)
  | 72, false => some (false, Dir.R, some 73)
  | 72, true => some (true, Dir.R, some 71)
  | 73, false => some (false, Dir.L, some 37)
  | 73, true => some (true, Dir.L, some 73)
  | 74, false => some (false, Dir.R, some 21)
  | 74, true => some (false, Dir.R, some 75)
  | 75, false => some (false, Dir.R, some 76)
  | 75, true => some (true, Dir.R, some 80)
  | 76, false => some (false, Dir.R, some 77)
  | 76, true => some (true, Dir.R, some 75)
  | 77, false => some (false, Dir.L, some 8)
  | 77, true => some (true, Dir.L, some 30)
  | 78, false => some (true, Dir.L, some 79)
  | 78, true => some (true, Dir.L, some 9)
  | 79, false => some (false, Dir.R, some 52)
  | 79, true => some (false, Dir.L, some 78)
  | 80, false => some (false, Dir.R, some 75)
  | 80, true => some (true, Dir.L, some 81)
  | 81, false => some (true, Dir.L, some 28)
  | 81, true => some (true, Dir.L, some 31)
  | 82, false => some (true, Dir.L, some 83)
  | 82, true => some (false, Dir.L, some 81)
  | 83, false => some (true, Dir.L, some 61)
  | 83, true => some (false, Dir.L, some 28)
  | 84, false => some (false, Dir.R, some 85)
  | 84, true => some (true, Dir.R, some 85)
  | 85, false => some (false, Dir.L, some 61)
  | 85, true => some (true, Dir.R, some 84)
  | 86, false => some (true, Dir.L, some 88)
  | 86, true => some (true, Dir.L, some 9)
  | 87, false => some (false, Dir.L, some 10)
  | 87, true => some (true, Dir.L, some 10)
  | 88, false => some (true, Dir.L, some 90)
  | 88, true => some (true, Dir.L, some 89)
  | 89, false => some (false, Dir.L, some 88)
  | 89, true => some (true, Dir.L, some 88)
  | 90, false => some (true, Dir.R, some 92)
  | 90, true => some (true, Dir.R, some 91)
  | 91, false => some (true, Dir.R, some 37)
  | 91, true => some (false, Dir.R, some 60)
  | 92, false => some (false, Dir.R, some 47)
  | 92, true => some (true, Dir.R, some 93)
  | 93, false => some (false, Dir.R, some 92)
  | 93, true => some (true, Dir.R, some 92)
  | 94, false => some (false, Dir.R, some 95)
  | 94, true => some (true, Dir.R, some 94)
  | 95, false => some (false, Dir.R, some 96)
  | 95, true => some (true, Dir.R, some 94)
  | 96, false => some (false, Dir.R, some 107)
  | 96, true => some (true, Dir.R, some 97)
  | 97, false => some (true, Dir.R, some 98)
  | 97, true => some (true, Dir.R, some 96)
  | 98, false => some (false, Dir.R, some 99)
  | 98, true => some (true, Dir.R, some 99)
  | 99, false => some (false, Dir.L, some 23)
  | 99, true => some (false, Dir.L, some 109)
  | 100, false => some (false, Dir.L, some 24)
  | 100, true => some (true, Dir.L, some 24)
  | 101, false => some (true, Dir.L, some 26)
  | 101, true => some (false, Dir.R, some 70)
  | 102, false => some (true, Dir.L, some 29)
  | 102, true => some (false, Dir.L, some 110)
  | 103, false => some (true, Dir.R, some 91)
  | 103, true => some (false, Dir.R, some 91)
  | 104, false => some (false, Dir.L, some 103)
  | 104, true => some (true, Dir.L, some 105)
  | 105, false => some (false, Dir.L, some 104)
  | 105, true => some (true, Dir.L, some 104)
  | 106, false => some (false, Dir.L, some 105)
  | 106, true => some (true, Dir.L, some 109)
  | 107, false => some (true, Dir.L, some 23)
  | 107, true => some (true, Dir.R, some 96)
  | 108, false => some (true, Dir.R, some 98)
  | 108, true => some (true, Dir.R, some 41)
  | 109, false => some (false, Dir.L, some 106)
  | 109, true => some (true, Dir.L, some 106)
  | 110, false => some (true, Dir.L, some 102)
  | 110, true => some (false, Dir.R, some 26)
  | _, _ => none

def BB111_OCOOOOOO_isAvoid : BootPred
  | 0, false => true
  | 1, false => true
  | 1, true => true
  | 2, false => true
  | 2, true => true
  | 3, false => true
  | 3, true => true
  | 4, false => true
  | 4, true => true
  | _, _ => false

def BB111_OCOOOOOO_isBoot : BootPred
  | 0, false => true
  | 1, false => true
  | 1, true => true
  | 2, false => true
  | 2, true => true
  | 3, false => true
  | 3, true => true
  | 4, false => true
  | 4, true => true
  | _, _ => false

theorem BB111_OCOOOOOO_canonical_1RB : BB111_OCOOOOOO_step 0 false = some (true, Dir.R, some 1) := rfl
theorem BB111_OCOOOOOO_total : checkTotal BB111_OCOOOOOO_step 111 = true := rfl
theorem BB111_OCOOOOOO_unique_halt : countHalts BB111_OCOOOOOO_step 111 = 1 := rfl
theorem BB111_OCOOOOOO_halt_slot : BB111_OCOOOOOO_step 15 false = some (false, Dir.L, none) := rfl

def BB111_OCOOOOOO_wins_0 : List WinSpec := [
  (14, 1, [false, false], 0, none, some [false, false], 2),
  (14, 1, [true, false], 1, some 14, some [false, false], 2),
  (14, 1, [true, true], 1, some 16, some [true, true], 4),
  (14, 1, [false, true], 1, some 14, some [false, false], 4),
  (16, 1, [false, false], 2, some 5, some [false, false], 3),
  (16, 1, [true, false], 1, some 16, some [true, true], 2),
  (16, 1, [true, true], 2, some 20, some [false, false], 3),
  (16, 1, [false, true], 1, some 16, some [true, true], 4),
  (20, 0, [false, false], 1, some 31, some [false, false], 3),
  (20, 0, [true, false], 2, some 20, some [true, false], 2),
  (20, 0, [true, true], 2, some 21, some [true, false], 2),
  (20, 0, [false, true], 2, some 20, some [false, true], 2),
  (21, 0, [true, false], 2, some 21, some [true, false], 2),
  (21, 0, [true, true], 2, some 75, some [true, false], 2),
  (21, 0, [false, true], 2, some 21, some [false, true], 2),
  (75, 0, [true, false], 2, some 75, some [true, false], 2),
  (75, 0, [true, true], 1, some 31, some [true, true], 3),
  (75, 0, [false, true], 2, some 75, some [false, true], 2),
  (31, 1, [false, false], 1, some 16, some [false, true], 2),
  (31, 1, [true, false], 1, some 31, some [true, false], 4),
  (31, 1, [false, true], 1, some 31, some [false, true], 2),
  (78, 1, [false, false], 2, some 53, some [false, false], 3),
  (78, 1, [true, false], 1, some 78, some [false, true], 2),
  (78, 1, [false, true], 1, some 78, some [true, true], 2),
  (28, 1, [false, false], 1, some 16, some [false, false], 2),
  (28, 1, [true, false], 1, some 28, some [false, true], 4),
  (28, 1, [false, true], 1, some 28, some [true, true], 2),
  (34, 1, [true, false], 1, some 34, some [false, true], 2),
  (34, 1, [false, true], 1, some 34, some [true, true], 2),
  (5, 0, [true, false], 2, some 5, some [false, true], 4),
  (5, 0, [true, true], 2, some 5, some [true, false], 2),
  (5, 0, [false, true], 2, some 5, some [true, true], 2),
  (88, 1, [true, false], 2, some 60, some [true, false], 3),
  (88, 1, [true, true], 1, some 88, some [true, true], 2),
  (88, 1, [false, true], 1, some 88, some [false, true], 2),
]
theorem BB111_OCOOOOOO_wins_0_ok : (BB111_OCOOOOOO_wins_0).all (checkWinAvoid BB111_OCOOOOOO_step BB111_OCOOOOOO_isAvoid) = true := rfl

def BB111_OCOOOOOO_wins_1 : List WinSpec := [
  (88, 1, [false, false], 2, some 93, some [true, true], 3),
  (88, 1, [true, true], 1, some 88, some [true, true], 2),
  (88, 1, [false, true], 1, some 88, some [false, true], 2),
  (94, 0, [false, false], 2, some 96, some [false, false], 2),
  (94, 0, [true, true], 2, some 94, some [true, true], 2),
  (94, 0, [false, true], 2, some 94, some [false, true], 2),
  (96, 0, [false, false], 1, some 24, some [false, true], 3),
  (96, 0, [true, true], 2, some 96, some [true, true], 2),
  (96, 0, [false, true], 2, some 96, some [false, true], 2),
  (39, 0, [false, false], 2, some 41, some [false, false], 2),
  (39, 0, [true, true], 2, some 39, some [true, true], 2),
  (39, 0, [false, true], 2, some 39, some [false, true], 2),
  (41, 0, [true, true], 2, some 41, some [true, true], 2),
  (41, 0, [false, true], 2, some 41, some [false, true], 2),
  (106, 1, [false, false], 1, some 104, some [false, false], 2),
  (106, 1, [true, true], 1, some 106, some [true, true], 2),
  (106, 1, [false, true], 1, some 106, some [false, true], 2),
  (104, 1, [true, true], 1, some 104, some [true, true], 2),
  (104, 1, [false, true], 1, some 104, some [false, true], 2),
  (24, 1, [false, false], 1, some 26, some [false, false], 2),
  (24, 1, [true, true], 1, some 24, some [true, true], 2),
  (24, 1, [false, true], 1, some 24, some [false, true], 2),
  (26, 1, [false, false], 1, some 102, some [false, true], 2),
  (26, 1, [true, true], 1, some 26, some [false, true], 4),
  (26, 1, [false, true], 1, some 26, some [true, false], 2),
  (102, 1, [false, false], 1, some 16, some [false, true], 2),
  (102, 1, [true, true], 1, some 102, some [false, true], 4),
  (102, 1, [false, true], 1, some 102, some [true, false], 2),
  (46, 1, [false, false], 1, some 50, some [true, false], 4),
  (46, 1, [true, true], 1, some 46, some [false, false], 2),
  (46, 1, [false, true], 1, some 46, some [false, false], 4),
  (50, 1, [false, false], 2, some 53, some [false, false], 3),
  (50, 1, [true, false], 1, some 50, some [false, true], 4),
  (50, 1, [true, true], 1, some 50, some [true, true], 2),
  (50, 1, [false, true], 1, some 50, some [false, true], 2),
]
theorem BB111_OCOOOOOO_wins_1_ok : (BB111_OCOOOOOO_wins_1).all (checkWinAvoid BB111_OCOOOOOO_step BB111_OCOOOOOO_isAvoid) = true := rfl

def BB111_OCOOOOOO_wins_2 : List WinSpec := [
  (84, 0, [true, true], 2, some 84, some [true, true], 2),
  (84, 0, [false, true], 2, some 84, some [false, true], 2),
  (10, 1, [true, true], 1, some 10, some [true, true], 2),
  (10, 1, [false, true], 1, some 10, some [false, true], 2),
  (60, 0, [true, false], 1, some 68, some [false, false], 3),
  (60, 0, [true, true], 2, some 53, some [false, false], 2),
  (60, 0, [false, true], 2, some 62, some [false, false], 2),
  (53, 0, [false, false], 1, some 56, some [true, true], 5),
  (53, 0, [true, false], 2, some 53, some [true, false], 4),
  (53, 0, [true, true], 2, some 53, some [true, true], 2),
  (53, 0, [false, true], 2, some 53, some [false, true], 2),
  (56, 1, [false, false], 2, some 60, some [true, true], 3),
  (56, 1, [true, false], 1, some 56, some [true, false], 2),
  (56, 1, [true, true], 1, some 56, some [true, true], 2),
  (56, 1, [false, true], 1, some 56, some [false, true], 2),
  (62, 0, [false, false], 1, some 65, some [false, true], 3),
  (62, 0, [true, false], 2, some 62, some [true, false], 4),
  (62, 0, [true, true], 2, some 62, some [true, true], 2),
  (62, 0, [false, true], 2, some 62, some [false, true], 2),
  (65, 1, [false, false], 2, some 60, some [false, true], 3),
  (65, 1, [true, false], 1, some 65, some [true, false], 2),
  (65, 1, [true, true], 1, some 65, some [true, true], 2),
  (65, 1, [false, true], 1, some 65, some [false, true], 4),
  (68, 1, [false, false], 2, some 71, some [false, false], 3),
  (68, 1, [true, false], 1, some 88, some [false, true], 2),
  (68, 1, [true, true], 1, some 68, some [true, true], 2),
  (68, 1, [false, true], 1, some 68, some [false, true], 2),
  (71, 0, [false, false], 2, some 73, some [false, false], 2),
  (71, 0, [true, true], 2, some 71, some [true, true], 2),
  (71, 0, [false, true], 2, some 71, some [false, true], 2),
  (93, 0, [false, false], 2, some 47, some [false, false], 2),
  (93, 0, [true, true], 2, some 93, some [true, true], 2),
  (93, 0, [false, true], 2, some 93, some [false, true], 2),
  (47, 0, [false, false], 1, some 50, some [true, false], 3),
  (47, 0, [true, true], 2, some 47, some [true, true], 2),
]
theorem BB111_OCOOOOOO_wins_2_ok : (BB111_OCOOOOOO_wins_2).all (checkWinAvoid BB111_OCOOOOOO_step BB111_OCOOOOOO_isAvoid) = true := rfl

def BB111_OCOOOOOO_wins_3 : List WinSpec := [
  (47, 0, [false, true], 2, some 47, some [false, true], 4),
  (21, 0, [false, false, true, false], 1, some 31, some [false, false, true, false], 7),
  (21, 0, [false, false, true, true], 1, some 34, some [false, false, true, false], 7),
  (75, 0, [false, false, false, false], 1, some 78, some [true, false, false, false], 5),
  (75, 0, [false, false, true, false], 1, some 31, some [false, false, true, false], 5),
  (75, 0, [false, false, true, true], 1, some 31, some [false, false, true, true], 5),
  (5, 0, [false, false, false, false], 1, some 14, some [false, false, false, false], 9),
  (5, 0, [false, false, true, false], 1, some 88, some [true, false, true, true], 9),
  (73, 2, [false, false, false, false], 1, some 14, some [false, false, false, false], 11),
  (73, 2, [false, false, true, true], 2, some 73, some [true, true, false, false], 10),
  (73, 2, [false, false, false, true], 2, some 73, some [false, true, false, false], 4),
  (10, 1, [false, false, true, true], 1, some 16, some [false, false, true, false], 6),
  (84, 2, [true, true, false, false], 1, some 10, some [false, true, false, false], 7),
  (21, 2, [true, false, false, false, false, false], 1, some 28, some [true, true, false, false, false, false], 7),
  (41, 0, [true, false, false, false], 1, some 46, some [false, false, false, false], 9),
  (41, 0, [true, false, true, true], 2, some 84, some [true, true, true, true], 4),
  (41, 0, [true, false, false, true], 2, some 84, some [true, true, false, true], 4),
  (96, 0, [true, false, false, false], 1, some 24, some [true, true, false, false], 7),
  (96, 0, [true, false, true, true], 1, some 106, some [true, true, true, false], 7),
  (96, 0, [true, false, false, true], 1, some 106, some [true, true, false, false], 7),
  (41, 0, [false, false, true, true], 1, some 106, some [false, true, true, false], 7),
  (41, 0, [false, false, false, true], 1, some 106, some [false, true, false, false], 7),
  (34, 1, [false, false, true, true], 2, some 94, some [false, false, false, false], 5),
  (34, 1, [false, false, false, true], 2, some 39, some [false, false, true, false], 5),
  (104, 1, [false, false, true, true], 2, some 94, some [true, true, false, false], 5),
  (104, 1, [false, false, false, true], 2, some 39, some [true, true, true, false], 5),
  (104, 1, [true, false, true, true], 2, some 94, some [false, true, false, false], 5),
  (104, 1, [true, false, false, true], 2, some 39, some [false, true, true, false], 5),
]
theorem BB111_OCOOOOOO_wins_3_ok : (BB111_OCOOOOOO_wins_3).all (checkWinAvoid BB111_OCOOOOOO_step BB111_OCOOOOOO_isAvoid) = true := rfl

theorem BB111_OCOOOOOO_boot_strict_ok :
    runBlankOnly BB111_OCOOOOOO_step BB111_OCOOOOOO_isBoot 108 =
      some (5, [true, true], true, [false, false, true, false, true, false, true, false, true, false, true, false, true]) := rfl

-- Round 1 @ step 133: OCOOOOOO = D(0,W_{W_{W_{W_{W_{1}}}}})
theorem BB111_OCOOOOOO_round1_ok :
    runBlankAfter BB111_OCOOOOOO_step BB111_OCOOOOOO_isAvoid 108 25 =
      some (14, [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true], true, []) := rfl

-- Round 2 @ step 593: OCOOOOOCOOOO = D(0,W_{W_{W_{W_{D(0,W_{W_{W_{1}}})}}}})
theorem BB111_OCOOOOOO_round2_ok :
    runBlankAfter BB111_OCOOOOOO_step BB111_OCOOOOOO_isAvoid 108 485 =
      some (14, [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true], true, []) := rfl

-- =============================================================================
-- BB111_Disjoint_OCOOOOCOOO: BB(111) EBO-TRIM (core=107, +4 boot -> OCOOOOCOOO = D(0, W_{W_{W_{psi_0(W_{W_1})}}}) = step(psi_0(W_{W_{W_{W_1}}}), 2))
-- =============================================================================
def BB111_Disjoint_OCOOOOCOOO_step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.R, some 3)
  | 1, false => some (true, Dir.L, some 2)
  | 1, true => some (true, Dir.L, some 3)
  | 2, false => some (true, Dir.R, some 4)
  | 2, true => some (false, Dir.L, some 3)
  | 3, false => some (true, Dir.R, some 0)
  | 3, true => some (false, Dir.L, some 1)
  | 4, false => some (true, Dir.R, some 6)
  | 4, true => some (true, Dir.R, some 5)
  | 5, false => some (true, Dir.R, some 4)
  | 5, true => some (false, Dir.L, some 83)
  | 6, false => some (false, Dir.L, some 7)
  | 6, true => some (false, Dir.R, some 4)
  | 7, false => some (false, Dir.R, some 22)
  | 7, true => some (false, Dir.L, some 8)
  | 8, false => some (false, Dir.L, some 9)
  | 8, true => some (true, Dir.L, some 9)
  | 9, false => some (true, Dir.R, some 10)
  | 9, true => some (true, Dir.L, some 8)
  | 10, false => some (true, Dir.L, some 11)
  | 10, true => some (true, Dir.L, some 7)
  | 11, false => some (false, Dir.R, some 13)
  | 11, true => some (true, Dir.R, some 12)
  | 12, false => some (false, Dir.R, some 11)
  | 12, true => some (true, Dir.R, some 11)
  | 13, false => some (true, Dir.L, some 14)
  | 13, true => some (true, Dir.R, some 11)
  | 14, false => some (true, Dir.L, some 15)
  | 14, true => some (true, Dir.R, some 19)
  | 15, false => some (false, Dir.L, some 16)
  | 15, true => some (false, Dir.L, some 7)
  | 16, false => some (false, Dir.R, some 82)
  | 16, true => some (false, Dir.L, some 17)
  | 17, false => some (false, Dir.L, some 18)
  | 17, true => some (true, Dir.L, some 18)
  | 18, false => some (true, Dir.R, some 19)
  | 18, true => some (true, Dir.L, some 17)
  | 19, false => some (false, Dir.R, some 20)
  | 19, true => some (true, Dir.L, some 16)
  | 20, false => some (false, Dir.R, some 21)
  | 20, true => some (true, Dir.R, some 21)
  | 21, false => some (false, Dir.L, some 14)
  | 21, true => some (true, Dir.R, some 20)
  | 22, false => some (false, Dir.R, some 23)
  | 22, true => some (true, Dir.R, some 23)
  | 23, false => some (true, Dir.R, some 24)
  | 23, true => some (true, Dir.R, some 22)
  | 24, false => some (false, Dir.L, some 25)
  | 24, true => some (false, Dir.R, some 88)
  | 25, false => some (true, Dir.R, some 45)
  | 25, true => some (false, Dir.L, some 26)
  | 26, false => some (false, Dir.L, some 28)
  | 26, true => some (true, Dir.L, some 27)
  | 27, false => some (true, Dir.L, some 67)
  | 27, true => some (true, Dir.L, some 26)
  | 28, false => some (false, Dir.L, some 29)
  | 28, true => some (true, Dir.L, some 26)
  | 29, false => some (false, Dir.R, some 30)
  | 29, true => some (true, Dir.R, some 29)
  | 30, false => some (true, Dir.L, some 31)
  | 30, true => some (false, Dir.L, some 57)
  | 31, false => some (false, Dir.L, some 32)
  | 31, true => some (false, Dir.L, some 59)
  | 32, false => some (false, Dir.R, some 33)
  | 32, true => some (false, Dir.L, some 29)
  | 33, false => some (true, Dir.L, some 34)
  | 33, true => some (true, Dir.L, some 36)
  | 34, false => some (false, Dir.R, some 35)
  | 34, true => some (false, Dir.R, some 33)
  | 35, false => some (false, Dir.R, none)
  | 35, true => some (false, Dir.R, some 34)
  | 36, false => some (true, Dir.R, some 37)
  | 36, true => some (false, Dir.R, some 38)
  | 37, false => some (false, Dir.L, some 86)
  | 37, true => some (true, Dir.R, some 36)
  | 38, false => some (true, Dir.L, some 36)
  | 38, true => some (false, Dir.L, some 39)
  | 39, false => some (false, Dir.L, some 40)
  | 39, true => some (false, Dir.L, some 41)
  | 40, false => some (false, Dir.L, some 50)
  | 40, true => some (true, Dir.L, some 39)
  | 41, false => some (false, Dir.L, some 42)
  | 41, true => some (true, Dir.L, some 71)
  | 42, false => some (false, Dir.L, some 43)
  | 42, true => some (true, Dir.L, some 41)
  | 43, false => some (false, Dir.R, some 44)
  | 43, true => some (true, Dir.L, some 53)
  | 44, false => some (false, Dir.R, some 45)
  | 44, true => some (true, Dir.R, some 99)
  | 45, false => some (false, Dir.R, some 46)
  | 45, true => some (false, Dir.L, some 30)
  | 46, false => some (true, Dir.R, some 47)
  | 46, true => some (false, Dir.R, some 100)
  | 47, false => some (false, Dir.R, some 101)
  | 47, true => some (true, Dir.R, some 48)
  | 48, false => some (false, Dir.R, some 49)
  | 48, true => some (true, Dir.R, some 77)
  | 49, false => some (false, Dir.R, some 36)
  | 49, true => some (true, Dir.L, some 78)
  | 50, false => some (false, Dir.R, some 51)
  | 50, true => some (true, Dir.L, some 40)
  | 51, false => some (false, Dir.R, some 52)
  | 51, true => some (false, Dir.L, some 75)
  | 52, false => some (true, Dir.R, some 49)
  | 52, true => some (true, Dir.R, some 51)
  | 53, false => some (false, Dir.R, some 55)
  | 53, true => some (false, Dir.R, some 54)
  | 54, false => some (false, Dir.L, some 0)
  | 54, true => some (true, Dir.R, some 53)
  | 55, false => some (false, Dir.R, some 56)
  | 55, true => some (true, Dir.R, some 50)
  | 56, false => some (true, Dir.R, some 58)
  | 56, true => some (true, Dir.R, some 57)
  | 57, false => some (true, Dir.R, some 56)
  | 57, true => some (false, Dir.L, some 93)
  | 58, false => some (false, Dir.L, some 45)
  | 58, true => some (false, Dir.R, some 56)
  | 59, false => some (false, Dir.L, some 60)
  | 59, true => some (true, Dir.L, some 60)
  | 60, false => some (false, Dir.L, some 61)
  | 60, true => some (true, Dir.L, some 59)
  | 61, false => some (false, Dir.L, some 108)
  | 61, true => some (true, Dir.L, some 62)
  | 62, false => some (true, Dir.L, some 63)
  | 62, true => some (true, Dir.L, some 61)
  | 63, false => some (false, Dir.L, some 64)
  | 63, true => some (true, Dir.L, some 81)
  | 64, false => some (false, Dir.R, some 65)
  | 64, true => some (true, Dir.L, some 80)
  | 65, false => some (true, Dir.L, some 64)
  | 65, true => some (false, Dir.R, some 66)
  | 66, false => some (false, Dir.R, some 27)
  | 66, true => some (false, Dir.R, some 65)
  | 67, false => some (false, Dir.R, some 68)
  | 67, true => some (true, Dir.R, some 25)
  | 68, false => some (false, Dir.R, some 69)
  | 68, true => some (true, Dir.R, some 69)
  | 69, false => some (true, Dir.R, some 70)
  | 69, true => some (true, Dir.R, some 68)
  | 70, false => some (false, Dir.L, some 7)
  | 70, true => some (false, Dir.L, some 69)
  | 71, false => some (false, Dir.L, some 41)
  | 71, true => some (false, Dir.L, some 72)
  | 72, false => some (false, Dir.L, some 73)
  | 72, true => some (true, Dir.L, some 76)
  | 73, false => some (false, Dir.L, some 74)
  | 73, true => some (true, Dir.L, some 72)
  | 74, false => some (false, Dir.R, some 75)
  | 74, true => some (true, Dir.R, some 50)
  | 75, false => some (false, Dir.R, some 5)
  | 75, true => some (true, Dir.L, some 87)
  | 76, false => some (false, Dir.L, some 72)
  | 76, true => some (true, Dir.R, some 77)
  | 77, false => some (true, Dir.R, some 48)
  | 77, true => some (true, Dir.R, some 52)
  | 78, false => some (true, Dir.R, some 79)
  | 78, true => some (false, Dir.R, some 77)
  | 79, false => some (true, Dir.R, some 16)
  | 79, true => some (false, Dir.R, some 48)
  | 80, false => some (false, Dir.L, some 81)
  | 80, true => some (true, Dir.L, some 81)
  | 81, false => some (false, Dir.R, some 16)
  | 81, true => some (true, Dir.L, some 80)
  | 82, false => some (true, Dir.R, some 88)
  | 82, true => some (true, Dir.R, some 5)
  | 83, false => some (false, Dir.L, some 85)
  | 83, true => some (true, Dir.R, some 84)
  | 84, false => some (false, Dir.R, some 83)
  | 84, true => some (true, Dir.R, some 83)
  | 85, false => some (false, Dir.R, some 32)
  | 85, true => some (false, Dir.L, some 78)
  | 86, false => some (true, Dir.R, some 51)
  | 86, true => some (false, Dir.L, some 87)
  | 87, false => some (true, Dir.L, some 75)
  | 87, true => some (true, Dir.L, some 86)
  | 88, false => some (true, Dir.R, some 89)
  | 88, true => some (true, Dir.R, some 105)
  | 89, false => some (true, Dir.L, some 91)
  | 89, true => some (true, Dir.L, some 90)
  | 90, false => some (true, Dir.L, some 30)
  | 90, true => some (false, Dir.L, some 15)
  | 91, false => some (false, Dir.L, some 27)
  | 91, true => some (true, Dir.L, some 92)
  | 92, false => some (false, Dir.L, some 91)
  | 92, true => some (true, Dir.L, some 91)
  | 93, false => some (false, Dir.L, some 94)
  | 93, true => some (true, Dir.L, some 93)
  | 94, false => some (false, Dir.L, some 95)
  | 94, true => some (true, Dir.L, some 93)
  | 95, false => some (false, Dir.L, some 107)
  | 95, true => some (true, Dir.L, some 96)
  | 96, false => some (true, Dir.L, some 97)
  | 96, true => some (true, Dir.L, some 95)
  | 97, false => some (false, Dir.L, some 98)
  | 97, true => some (true, Dir.L, some 98)
  | 98, false => some (false, Dir.R, some 43)
  | 98, true => some (false, Dir.R, some 109)
  | 99, false => some (false, Dir.R, some 44)
  | 99, true => some (true, Dir.R, some 44)
  | 100, false => some (true, Dir.R, some 46)
  | 100, true => some (false, Dir.L, some 25)
  | 101, false => some (true, Dir.R, some 49)
  | 101, true => some (false, Dir.R, some 110)
  | 102, false => some (true, Dir.L, some 90)
  | 102, true => some (false, Dir.L, some 90)
  | 103, false => some (false, Dir.R, some 102)
  | 103, true => some (true, Dir.R, some 104)
  | 104, false => some (false, Dir.R, some 103)
  | 104, true => some (true, Dir.R, some 103)
  | 105, false => some (false, Dir.R, some 88)
  | 105, true => some (true, Dir.R, some 88)
  | 106, false => some (false, Dir.R, some 104)
  | 106, true => some (true, Dir.R, some 109)
  | 107, false => some (true, Dir.R, some 43)
  | 107, true => some (true, Dir.L, some 95)
  | 108, false => some (true, Dir.L, some 97)
  | 108, true => some (true, Dir.L, some 61)
  | 109, false => some (false, Dir.R, some 106)
  | 109, true => some (true, Dir.R, some 106)
  | 110, false => some (true, Dir.R, some 101)
  | 110, true => some (false, Dir.L, some 46)
  | _, _ => none

def BB111_Disjoint_OCOOOOCOOO_isAvoid : BootPred
  | 0, false => true
  | 0, true => true
  | 1, false => true
  | 1, true => true
  | 2, false => true
  | 2, true => true
  | 3, false => true
  | 3, true => true
  | 54, false => true
  | _, _ => false

def BB111_Disjoint_OCOOOOCOOO_isBoot : BootPred
  | 0, false => true
  | 0, true => true
  | 1, false => true
  | 1, true => true
  | 2, false => true
  | 2, true => true
  | 3, false => true
  | 3, true => true
  | _, _ => false

theorem BB111_Disjoint_OCOOOOCOOO_canonical_1RB : BB111_Disjoint_OCOOOOCOOO_step 0 false = some (true, Dir.R, some 1) := rfl
theorem BB111_Disjoint_OCOOOOCOOO_total : checkTotal BB111_Disjoint_OCOOOOCOOO_step 111 = true := rfl
theorem BB111_Disjoint_OCOOOOCOOO_unique_halt : countHalts BB111_Disjoint_OCOOOOCOOO_step 111 = 1 := rfl
theorem BB111_Disjoint_OCOOOOCOOO_halt_slot : BB111_Disjoint_OCOOOOCOOO_step 35 false = some (false, Dir.R, none) := rfl

def BB111_Disjoint_OCOOOOCOOO_wins_0 : List WinSpec := [
  (34, 0, [false, false], 0, none, some [false, false], 2),
  (34, 0, [false, true], 2, some 34, some [false, false], 2),
  (34, 0, [true, true], 2, some 36, some [true, true], 4),
  (34, 0, [true, false], 2, some 34, some [false, false], 4),
  (36, 0, [false, false], 1, some 87, some [false, false], 3),
  (36, 0, [false, true], 2, some 36, some [true, true], 2),
  (36, 0, [true, true], 1, some 40, some [false, false], 3),
  (36, 0, [true, false], 2, some 36, some [true, true], 4),
  (40, 1, [false, false], 2, some 52, some [false, false], 3),
  (40, 1, [false, true], 1, some 40, some [false, true], 2),
  (40, 1, [true, true], 1, some 41, some [false, true], 2),
  (40, 1, [true, false], 1, some 40, some [true, false], 2),
  (41, 1, [false, true], 1, some 41, some [false, true], 2),
  (41, 1, [true, true], 1, some 72, some [false, true], 2),
  (41, 1, [true, false], 1, some 41, some [true, false], 2),
  (72, 1, [false, true], 1, some 72, some [false, true], 2),
  (72, 1, [true, true], 2, some 52, some [true, true], 3),
  (72, 1, [true, false], 1, some 72, some [true, false], 2),
  (52, 0, [false, false], 2, some 36, some [true, false], 2),
  (52, 0, [false, true], 2, some 52, some [false, true], 4),
  (52, 0, [true, false], 2, some 52, some [true, false], 2),
  (4, 0, [false, false], 1, some 8, some [false, false], 3),
  (4, 0, [false, true], 2, some 4, some [true, false], 2),
  (4, 0, [true, false], 2, some 4, some [true, true], 2),
  (48, 0, [false, false], 2, some 36, some [false, false], 2),
  (48, 0, [false, true], 2, some 48, some [true, false], 4),
  (48, 0, [true, false], 2, some 48, some [true, true], 2),
  (56, 0, [false, true], 2, some 56, some [true, false], 2),
  (56, 0, [true, false], 2, some 56, some [true, true], 2),
  (87, 1, [false, true], 1, some 87, some [true, false], 4),
  (87, 1, [true, true], 1, some 87, some [false, true], 2),
  (87, 1, [true, false], 1, some 87, some [true, true], 2),
  (88, 0, [false, true], 1, some 15, some [false, true], 3),
  (88, 0, [true, true], 2, some 88, some [true, true], 2),
  (88, 0, [true, false], 2, some 88, some [true, false], 2),
]
theorem BB111_Disjoint_OCOOOOCOOO_wins_0_ok : (BB111_Disjoint_OCOOOOCOOO_wins_0).all (checkWinAvoid BB111_Disjoint_OCOOOOCOOO_step BB111_Disjoint_OCOOOOCOOO_isAvoid) = true := rfl

def BB111_Disjoint_OCOOOOCOOO_wins_1 : List WinSpec := [
  (88, 0, [false, false], 1, some 92, some [true, true], 3),
  (88, 0, [true, true], 2, some 88, some [true, true], 2),
  (88, 0, [true, false], 2, some 88, some [true, false], 2),
  (93, 1, [false, false], 1, some 95, some [false, false], 2),
  (93, 1, [true, true], 1, some 93, some [true, true], 2),
  (93, 1, [true, false], 1, some 93, some [true, false], 2),
  (95, 1, [false, false], 2, some 44, some [true, false], 3),
  (95, 1, [true, true], 1, some 95, some [true, true], 2),
  (95, 1, [true, false], 1, some 95, some [true, false], 2),
  (59, 1, [false, false], 1, some 61, some [false, false], 2),
  (59, 1, [true, true], 1, some 59, some [true, true], 2),
  (59, 1, [true, false], 1, some 59, some [true, false], 2),
  (61, 1, [true, true], 1, some 61, some [true, true], 2),
  (61, 1, [true, false], 1, some 61, some [true, false], 2),
  (106, 0, [false, false], 2, some 103, some [false, false], 2),
  (106, 0, [true, true], 2, some 106, some [true, true], 2),
  (106, 0, [true, false], 2, some 106, some [true, false], 2),
  (103, 0, [true, true], 2, some 103, some [true, true], 2),
  (103, 0, [true, false], 2, some 103, some [true, false], 2),
  (44, 0, [false, false], 2, some 46, some [false, false], 2),
  (44, 0, [true, true], 2, some 44, some [true, true], 2),
  (44, 0, [true, false], 2, some 44, some [true, false], 2),
  (46, 0, [false, false], 2, some 101, some [true, false], 2),
  (46, 0, [true, true], 2, some 46, some [true, false], 4),
  (46, 0, [true, false], 2, some 46, some [false, true], 2),
  (101, 0, [false, false], 2, some 36, some [true, false], 2),
  (101, 0, [true, true], 2, some 101, some [true, false], 4),
  (101, 0, [true, false], 2, some 101, some [false, true], 2),
  (66, 0, [false, false], 2, some 69, some [false, true], 4),
  (66, 0, [true, true], 2, some 66, some [false, false], 2),
  (66, 0, [true, false], 2, some 66, some [false, false], 4),
  (69, 0, [false, false], 1, some 8, some [false, false], 3),
  (69, 0, [false, true], 2, some 69, some [true, false], 4),
  (69, 0, [true, true], 2, some 69, some [true, true], 2),
  (69, 0, [true, false], 2, some 69, some [true, false], 2),
]
theorem BB111_Disjoint_OCOOOOCOOO_wins_1_ok : (BB111_Disjoint_OCOOOOCOOO_wins_1).all (checkWinAvoid BB111_Disjoint_OCOOOOCOOO_step BB111_Disjoint_OCOOOOCOOO_isAvoid) = true := rfl

def BB111_Disjoint_OCOOOOCOOO_wins_2 : List WinSpec := [
  (80, 1, [true, true], 1, some 80, some [true, true], 2),
  (80, 1, [true, false], 1, some 80, some [true, false], 2),
  (83, 0, [true, true], 2, some 83, some [true, true], 2),
  (83, 0, [true, false], 2, some 83, some [true, false], 2),
  (15, 1, [false, true], 2, some 23, some [false, false], 3),
  (15, 1, [true, true], 1, some 8, some [false, false], 2),
  (15, 1, [true, false], 1, some 17, some [false, false], 2),
  (8, 1, [false, false], 2, some 11, some [true, true], 5),
  (8, 1, [false, true], 1, some 8, some [false, true], 4),
  (8, 1, [true, true], 1, some 8, some [true, true], 2),
  (8, 1, [true, false], 1, some 8, some [true, false], 2),
  (11, 0, [false, false], 1, some 15, some [true, true], 3),
  (11, 0, [false, true], 2, some 11, some [false, true], 2),
  (11, 0, [true, true], 2, some 11, some [true, true], 2),
  (11, 0, [true, false], 2, some 11, some [true, false], 2),
  (17, 1, [false, false], 2, some 20, some [true, false], 3),
  (17, 1, [false, true], 1, some 17, some [false, true], 4),
  (17, 1, [true, true], 1, some 17, some [true, true], 2),
  (17, 1, [true, false], 1, some 17, some [true, false], 2),
  (20, 0, [false, false], 1, some 15, some [true, false], 3),
  (20, 0, [false, true], 2, some 20, some [false, true], 2),
  (20, 0, [true, true], 2, some 20, some [true, true], 2),
  (20, 0, [true, false], 2, some 20, some [true, false], 4),
  (23, 0, [false, false], 1, some 26, some [false, false], 3),
  (23, 0, [false, true], 2, some 88, some [true, false], 2),
  (23, 0, [true, true], 2, some 23, some [true, true], 2),
  (23, 0, [true, false], 2, some 23, some [true, false], 2),
  (26, 1, [false, false], 1, some 29, some [false, false], 2),
  (26, 1, [true, true], 1, some 26, some [true, true], 2),
  (26, 1, [true, false], 1, some 26, some [true, false], 2),
  (92, 1, [false, false], 1, some 27, some [false, false], 2),
  (92, 1, [true, true], 1, some 92, some [true, true], 2),
  (92, 1, [true, false], 1, some 92, some [true, false], 2),
  (27, 1, [false, false], 2, some 69, some [false, true], 3),
  (27, 1, [true, true], 1, some 27, some [true, true], 2),
]
theorem BB111_Disjoint_OCOOOOCOOO_wins_2_ok : (BB111_Disjoint_OCOOOOCOOO_wins_2).all (checkWinAvoid BB111_Disjoint_OCOOOOCOOO_step BB111_Disjoint_OCOOOOCOOO_isAvoid) = true := rfl

def BB111_Disjoint_OCOOOOCOOO_wins_3 : List WinSpec := [
  (27, 1, [true, false], 1, some 27, some [true, false], 4),
  (41, 3, [false, true, false, false], 2, some 52, some [false, true, false, false], 7),
  (41, 3, [true, true, false, false], 2, some 56, some [false, true, false, false], 7),
  (72, 3, [false, false, false, false], 2, some 4, some [false, false, false, true], 5),
  (72, 3, [false, true, false, false], 2, some 52, some [false, true, false, false], 5),
  (72, 3, [true, true, false, false], 2, some 52, some [true, true, false, false], 5),
  (87, 3, [false, false, false, false], 2, some 34, some [false, false, false, false], 9),
  (87, 3, [false, true, false, false], 2, some 88, some [true, true, false, true], 9),
  (29, 1, [false, false, false, false], 2, some 34, some [false, false, false, false], 11),
  (29, 1, [true, true, false, false], 1, some 29, some [false, false, true, true], 10),
  (29, 1, [true, false, false, false], 1, some 29, some [false, false, true, false], 4),
  (83, 2, [true, true, false, false], 2, some 36, some [false, true, false, false], 6),
  (80, 1, [false, false, true, true], 2, some 83, some [false, false, true, false], 7),
  (41, 3, [false, false, false, false, false, true], 2, some 48, some [false, false, false, false, true, true], 7),
  (61, 3, [false, false, false, true], 2, some 66, some [false, false, false, false], 9),
  (61, 3, [true, true, false, true], 1, some 80, some [true, true, true, true], 4),
  (61, 3, [true, false, false, true], 1, some 80, some [true, false, true, true], 4),
  (95, 3, [false, false, false, true], 2, some 44, some [false, false, true, true], 7),
  (95, 3, [true, true, false, true], 2, some 106, some [false, true, true, true], 7),
  (95, 3, [true, false, false, true], 2, some 106, some [false, false, true, true], 7),
  (61, 3, [true, true, false, false], 2, some 106, some [false, true, true, false], 7),
  (61, 3, [true, false, false, false], 2, some 106, some [false, false, true, false], 7),
  (56, 2, [true, true, false, false], 1, some 93, some [false, false, false, false], 5),
  (56, 2, [true, false, false, false], 1, some 59, some [false, true, false, false], 5),
  (103, 2, [true, true, false, false], 1, some 93, some [false, false, true, true], 5),
  (103, 2, [true, false, false, false], 1, some 59, some [false, true, true, true], 5),
  (103, 2, [true, true, false, true], 1, some 93, some [false, false, true, false], 5),
  (103, 2, [true, false, false, true], 1, some 59, some [false, true, true, false], 5),
]
theorem BB111_Disjoint_OCOOOOCOOO_wins_3_ok : (BB111_Disjoint_OCOOOOCOOO_wins_3).all (checkWinAvoid BB111_Disjoint_OCOOOOCOOO_step BB111_Disjoint_OCOOOOCOOO_isAvoid) = true := rfl

theorem BB111_Disjoint_OCOOOOCOOO_boot_strict_ok :
    runBlankOnly BB111_Disjoint_OCOOOOCOOO_step BB111_Disjoint_OCOOOOCOOO_isBoot 23 =
      some (4, [true], true, [false, true, false, true, false, false, true]) := rfl

-- Round 1 @ step 273: OCOOOOCOOO = D(0,W_{W_{W_{D(0,W_{W_{1}})}}})
theorem BB111_Disjoint_OCOOOOCOOO_round1_ok :
    runBlankAfter BB111_Disjoint_OCOOOOCOOO_step BB111_Disjoint_OCOOOOCOOO_isAvoid 23 250 =
      some (34, [], true, [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true]) := rfl

-- Round 2 @ step 495: OCOOOOCOOCO = D(0,W_{W_{W_{D(0,W_{w})}}})
theorem BB111_Disjoint_OCOOOOCOOO_round2_ok :
    runBlankAfter BB111_Disjoint_OCOOOOCOOO_step BB111_Disjoint_OCOOOOCOOO_isAvoid 23 472 =
      some (34, [], true, [true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true]) := rfl

#print axioms BB110_OCOOOCOO_canonical_1RB
#print axioms BB110_OCOOOCOO_total
#print axioms BB110_OCOOOCOO_unique_halt
#print axioms BB110_OCOOOCOO_halt_slot
#print axioms BB110_OCOOOCOO_wins_0_ok
#print axioms BB110_OCOOOCOO_wins_1_ok
#print axioms BB110_OCOOOCOO_wins_2_ok
#print axioms BB110_OCOOOCOO_wins_3_ok
#print axioms BB110_OCOOOCOO_boot_strict_ok
#print axioms BB110_OCOOOCOO_round1_ok
#print axioms BB110_OCOOOCOO_round2_ok
#print axioms BB111_OCOOOOOO_canonical_1RB
#print axioms BB111_OCOOOOOO_total
#print axioms BB111_OCOOOOOO_unique_halt
#print axioms BB111_OCOOOOOO_halt_slot
#print axioms BB111_OCOOOOOO_wins_0_ok
#print axioms BB111_OCOOOOOO_wins_1_ok
#print axioms BB111_OCOOOOOO_wins_2_ok
#print axioms BB111_OCOOOOOO_wins_3_ok
#print axioms BB111_OCOOOOOO_boot_strict_ok
#print axioms BB111_OCOOOOOO_round1_ok
#print axioms BB111_OCOOOOOO_round2_ok
#print axioms BB111_Disjoint_OCOOOOCOOO_canonical_1RB
#print axioms BB111_Disjoint_OCOOOOCOOO_total
#print axioms BB111_Disjoint_OCOOOOCOOO_unique_halt
#print axioms BB111_Disjoint_OCOOOOCOOO_halt_slot
#print axioms BB111_Disjoint_OCOOOOCOOO_wins_0_ok
#print axioms BB111_Disjoint_OCOOOOCOOO_wins_1_ok
#print axioms BB111_Disjoint_OCOOOOCOOO_wins_2_ok
#print axioms BB111_Disjoint_OCOOOOCOOO_wins_3_ok
#print axioms BB111_Disjoint_OCOOOOCOOO_boot_strict_ok
#print axioms BB111_Disjoint_OCOOOOCOOO_round1_ok
#print axioms BB111_Disjoint_OCOOOOCOOO_round2_ok
