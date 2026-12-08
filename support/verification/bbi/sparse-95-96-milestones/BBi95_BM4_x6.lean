-- maxilism | CC BY 4.0
-- Native 95-instruction BM4 table with H = 9, K = 19 and margin 11. See PROOF.md for the hierarchy bound.
-- Zero external imports, zero sorry, zero axiom, zero native_decide.
set_option maxRecDepth 400000
set_option maxHeartbeats 24000000

namespace BBi95_BM4_x6

inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr

-- Exact BB_i(k) semantics: `none` IS an undefined slot = immediate HALT (0 instruction cost).
abbrev StepFn := Nat → Nat → Option (Nat × Dir × Nat)
abbrev SlotPred := Nat → Nat → Bool

structure Config where
  q : Nat
  left : List Nat
  cur : Nat
  right : List Nat
  deriving DecidableEq, Repr

def pushTrim (s : Nat) (xs : List Nat) : List Nat :=
  match s, xs with
  | 0, [] => []
  | _, _ => s :: xs

def moveZip (l : List Nat) (w : Nat) (r : List Nat) (d : Dir) :
    List Nat × Nat × List Nat :=
  match d with
  | Dir.L =>
    match l with
    | [] => ([], 0, pushTrim w r)
    | c :: tl => (tl, c, pushTrim w r)
  | Dir.R =>
    match r with
    | [] => (pushTrim w l, 0, [])
    | c :: tl => (pushTrim w l, c, tl)

def runNAvoid (step : StepFn) (avoid : SlotPred) : Nat → Config → Option Config
  | 0, cfg => some cfg
  | n + 1, cfg =>
    if avoid cfg.q cfg.cur then none
    else
      match step cfg.q cfg.cur with
      | some (w, d, nq) =>
        let (l', c', r') := moveZip cfg.left w cfg.right d
        runNAvoid step avoid n ⟨nq, l', c', r'⟩
      | none => none

def isBlankTape (l : List Nat) (c : Nat) (r : List Nat) : Bool :=
  l.isEmpty && (c == 0) && r.isEmpty

-- This runner requires a nonblank tape after every executed transition.
-- The separate halt equation checks the terminal configuration.
def runNAvoidNonBlank (step : StepFn) (avoid : SlotPred) : Nat → Config → Option Config
  | 0, cfg => some cfg
  | n + 1, cfg =>
    if avoid cfg.q cfg.cur then none
    else
      match step cfg.q cfg.cur with
      | some (w, d, nq) =>
        let (l', c', r') := moveZip cfg.left w cfg.right d
        if isBlankTape l' c' r' then none
        else runNAvoidNonBlank step avoid n ⟨nq, l', c', r'⟩
      | none => none

-- Exact BB_i undefined-slot HALT check: succeeds iff `step cfg.q cfg.cur == none` (and not avoided).
def checkUndefHalt (step : StepFn) (avoid : SlotPred) (cfg : Config) :
    Option (List Nat × Nat × List Nat) :=
  if avoid cfg.q cfg.cur then none
  else
    match step cfg.q cfg.cur with
    | none => some (cfg.left, cfg.cur, cfg.right)
    | some _ => none

def countRow (step : StepFn) (q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (match step q m with | some _ => 1 | none => 0) + countRow step q m

def definedCount (step : StepFn) (M : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => countRow step q M + definedCount step M q

def runNCheckTNF (step : StepFn) (Q M : Nat) : Nat → Config → List Nat → List Nat → Bool
  | 0, _, seenQ, seenS => (seenQ.length == Q) && (seenS.length == M)
  | n + 1, cfg, seenQ, seenS =>
    if (seenQ.length == Q) && (seenS.length == M) then true
    else
      match step cfg.q cfg.cur with
      | some (w, d, nq) =>
        let okS := if seenS.contains w then true else (w == seenS.length)
        let okQ := if seenQ.contains nq then true else (nq == seenQ.length)
        if !okS || !okQ then false
        else
          let seenS' := if seenS.contains w then seenS else seenS ++ [w]
          let seenQ' := if seenQ.contains nq then seenQ else seenQ ++ [nq]
          let (l', c', r') := moveZip cfg.left w cfg.right d
          runNCheckTNF step Q M n ⟨nq, l', c', r'⟩ seenQ' seenS'
      | none => false

def runNCheckTNFPrefix (step : StepFn) : Nat → Config → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | n + 1, cfg, seenQ, seenS =>
    match step cfg.q cfg.cur with
    | some (w, d, nq) =>
      let okS := if seenS.contains w then true else (w == seenS.length)
      let okQ := if seenQ.contains nq then true else (nq == seenQ.length)
      if !okS || !okQ then false
      else
        let seenS' := if seenS.contains w then seenS else seenS ++ [w]
        let seenQ' := if seenQ.contains nq then seenQ else seenQ ++ [nq]
        let (l', c', r') := moveZip cfg.left w cfg.right d
        runNCheckTNFPrefix step n ⟨nq, l', c', r'⟩ seenQ' seenS'
    | none => false

def rep (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => x :: rep x n

theorem rep_append_cons (x : Nat) (k : Nat) (ys : List Nat) :
    rep x k ++ x :: ys = rep x (k + 1) ++ ys := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change x :: (rep x m ++ x :: ys) = x :: (rep x (m + 1) ++ ys)
    rw [ih]

theorem runNAvoid_add (step : StepFn) (avoid : SlotPred) (a b : Nat) (cfg : Config) :
    runNAvoid step avoid (a + b) cfg = (runNAvoid step avoid a cfg).bind (runNAvoid step avoid b) := by
  induction a generalizing cfg with
  | zero =>
    simp [runNAvoid, Option.bind]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [runNAvoid]
    by_cases h : avoid cfg.q cfg.cur = true
    · simp [h, Option.bind]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases step cfg.q cfg.cur with
      | none => rfl
      | some tr =>
        rcases tr with ⟨w, d, nq⟩
        simpa [Option.bind] using ih ⟨nq, (moveZip cfg.left w cfg.right d).1,
          (moveZip cfg.left w cfg.right d).2.1, (moveZip cfg.left w cfg.right d).2.2⟩

theorem runNAvoid_split (step : StepFn) (avoid : SlotPred) (n a b : Nat) (cfg : Config)
    (h : n = a + b) :
    runNAvoid step avoid n cfg = (runNAvoid step avoid a cfg).bind (runNAvoid step avoid b) := by
  rw [h, runNAvoid_add]

theorem runNAvoid_chain {step : StepFn} {avoid : SlotPred}
    {n a b : Nat} {c0 c1 c2 : Config}
    (hn : n = a + b)
    (h1 : runNAvoid step avoid a c0 = some c1)
    (h2 : runNAvoid step avoid b c1 = some c2) :
    runNAvoid step avoid n c0 = some c2 := by
  rw [hn, runNAvoid_add, h1]; exact h2

theorem runNAvoidNonBlank_add (step : StepFn) (avoid : SlotPred) (a b : Nat) (cfg : Config) :
    runNAvoidNonBlank step avoid (a + b) cfg =
      (runNAvoidNonBlank step avoid a cfg).bind (runNAvoidNonBlank step avoid b) := by
  induction a generalizing cfg with
  | zero =>
    simp [runNAvoidNonBlank, Option.bind]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [runNAvoidNonBlank]
    by_cases h : avoid cfg.q cfg.cur = true
    · simp [h, Option.bind]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases step cfg.q cfg.cur with
      | none => rfl
      | some tr =>
        rcases tr with ⟨w, d, nq⟩
        dsimp only
        by_cases hb : isBlankTape (moveZip cfg.left w cfg.right d).1
            (moveZip cfg.left w cfg.right d).2.1 (moveZip cfg.left w cfg.right d).2.2 = true
        · simp [hb, Option.bind]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          simpa [Option.bind] using ih ⟨nq, (moveZip cfg.left w cfg.right d).1,
            (moveZip cfg.left w cfg.right d).2.1, (moveZip cfg.left w cfg.right d).2.2⟩

theorem runNAvoidNonBlank_split (step : StepFn) (avoid : SlotPred) (n a b : Nat) (cfg : Config)
    (h : n = a + b) :
    runNAvoidNonBlank step avoid n cfg =
      (runNAvoidNonBlank step avoid a cfg).bind (runNAvoidNonBlank step avoid b) := by
  rw [h, runNAvoidNonBlank_add]

theorem runNAvoidNonBlank_chain {step : StepFn} {avoid : SlotPred}
    {n a b : Nat} {c0 c1 c2 : Config}
    (hn : n = a + b)
    (h1 : runNAvoidNonBlank step avoid a c0 = some c1)
    (h2 : runNAvoidNonBlank step avoid b c1 = some c2) :
    runNAvoidNonBlank step avoid n c0 = some c2 := by
  rw [hn, runNAvoidNonBlank_add, h1]; exact h2

def tmStep (q s : Nat) : Option (Nat × Dir × Nat) :=
  match q with
  | 0 =>
    match s with
    | 0 => some (1, Dir.R, 1)
    | 8 => some (2, Dir.R, 0)
    | 15 => some (1, Dir.L, 7)
    | _ => none
  | 1 =>
    match s with
    | 0 => some (0, Dir.R, 2)
    | 2 => some (2, Dir.R, 1)
    | _ => none
  | 2 =>
    match s with
    | 0 => some (0, Dir.R, 3)
    | _ => none
  | 3 =>
    match s with
    | 0 => some (0, Dir.R, 4)
    | _ => none
  | 4 =>
    match s with
    | 0 => some (2, Dir.L, 4)
    | 1 => some (1, Dir.R, 1)
    | 2 => some (2, Dir.R, 5)
    | _ => none
  | 5 =>
    match s with
    | 0 => some (2, Dir.R, 6)
    | 1 => some (2, Dir.R, 20)
    | 2 => some (2, Dir.R, 5)
    | 3 => some (2, Dir.R, 5)
    | 4 => some (4, Dir.R, 5)
    | 13 => some (4, Dir.R, 19)
    | _ => none
  | 6 =>
    match s with
    | 0 => some (3, Dir.L, 7)
    | _ => none
  | 7 =>
    match s with
    | 0 => some (0, Dir.R, 8)
    | 1 => some (1, Dir.L, 7)
    | 2 => some (2, Dir.L, 7)
    | 3 => some (3, Dir.L, 7)
    | 4 => some (4, Dir.L, 7)
    | 5 => some (0, Dir.R, 12)
    | 6 => some (7, Dir.R, 10)
    | 7 => some (4, Dir.R, 11)
    | 10 => some (10, Dir.R, 21)
    | 11 => some (12, Dir.R, 19)
    | 12 => some (12, Dir.L, 7)
    | 13 => some (13, Dir.L, 7)
    | 14 => some (14, Dir.R, 21)
    | 15 => some (15, Dir.L, 15)
    | _ => none
  | 8 =>
    match s with
    | 1 => some (4, Dir.R, 8)
    | 2 => some (4, Dir.R, 8)
    | 3 => some (1, Dir.R, 1)
    | 4 => some (5, Dir.R, 9)
    | _ => none
  | 9 =>
    match s with
    | 1 => some (4, Dir.R, 9)
    | 2 => some (6, Dir.R, 9)
    | 3 => some (1, Dir.R, 1)
    | 4 => some (4, Dir.R, 9)
    | _ => none
  | 10 =>
    match s with
    | 1 => some (4, Dir.R, 10)
    | 2 => some (2, Dir.R, 10)
    | 3 => some (1, Dir.R, 1)
    | 4 => some (4, Dir.R, 10)
    | 8 => some (8, Dir.L, 17)
    | 9 => some (9, Dir.R, 10)
    | 12 => some (12, Dir.R, 10)
    | 13 => some (2, Dir.R, 24)
    | _ => none
  | 11 =>
    match s with
    | 1 => some (2, Dir.R, 10)
    | 2 => some (2, Dir.R, 11)
    | 4 => some (4, Dir.R, 11)
    | _ => none
  | 12 =>
    match s with
    | 1 => some (4, Dir.R, 13)
    | 2 => some (2, Dir.R, 12)
    | 4 => some (4, Dir.R, 12)
    | _ => none
  | 13 =>
    match s with
    | 0 => some (0, Dir.L, 14)
    | 1 => some (4, Dir.R, 13)
    | 2 => some (4, Dir.R, 13)
    | 3 => some (4, Dir.R, 13)
    | _ => none
  | 14 =>
    match s with
    | 2 => some (8, Dir.L, 15)
    | 4 => some (0, Dir.L, 14)
    | _ => none
  | 15 =>
    match s with
    | 2 => some (2, Dir.L, 15)
    | 4 => some (9, Dir.L, 16)
    | 8 => some (8, Dir.L, 15)
    | 13 => some (2, Dir.R, 24)
    | _ => none
  | 16 =>
    match s with
    | 2 => some (2, Dir.L, 16)
    | 4 => some (10, Dir.R, 10)
    | _ => none
  | 17 =>
    match s with
    | 2 => some (8, Dir.L, 18)
    | 9 => some (11, Dir.R, 0)
    | _ => none
  | 18 =>
    match s with
    | 2 => some (2, Dir.L, 18)
    | 4 => some (4, Dir.L, 18)
    | 9 => some (9, Dir.L, 18)
    | 10 => some (4, Dir.L, 16)
    | _ => none
  | 19 =>
    match s with
    | 2 => some (13, Dir.R, 5)
    | _ => none
  | 20 =>
    match s with
    | 2 => some (1, Dir.R, 5)
    | 3 => some (1, Dir.R, 5)
    | _ => none
  | 21 =>
    match s with
    | 2 => some (14, Dir.R, 10)
    | 4 => some (10, Dir.L, 22)
    | 12 => some (4, Dir.L, 22)
    | _ => none
  | 22 =>
    match s with
    | 10 => some (4, Dir.R, 23)
    | 14 => some (2, Dir.L, 22)
    | _ => none
  | 23 =>
    match s with
    | 0 => some (2, Dir.L, 7)
    | 1 => some (2, Dir.R, 25)
    | 2 => some (2, Dir.R, 23)
    | 3 => some (3, Dir.R, 23)
    | 4 => some (4, Dir.R, 23)
    | 8 => some (8, Dir.R, 23)
    | 10 => some (10, Dir.R, 23)
    | 12 => some (12, Dir.R, 5)
    | 13 => some (4, Dir.R, 13)
    | 15 => some (8, Dir.R, 26)
    | _ => none
  | 24 =>
    match s with
    | 2 => some (13, Dir.R, 23)
    | 8 => some (8, Dir.L, 27)
    | _ => none
  | 25 =>
    match s with
    | 2 => some (1, Dir.R, 23)
    | 3 => some (15, Dir.R, 23)
    | _ => none
  | 26 =>
    match s with
    | 2 => some (15, Dir.R, 23)
    | _ => none
  | 27 =>
    match s with
    | 2 => some (13, Dir.R, 0)
    | _ => none
  | _ => none

def isCore (q s : Nat) : Bool :=
  match q with
  | 0 => (s == 0) || (s == 8) || (s == 15)
  | 5 => (s == 0) || (s == 1) || (s == 2) || (s == 3) || (s == 4) || (s == 13)
  | 6 => (s == 0)
  | 7 => (s == 1) || (s == 2) || (s == 3) || (s == 4) || (s == 10) || (s == 11) || (s == 12) || (s == 13) || (s == 14) || (s == 15)
  | 10 => (s == 2) || (s == 4) || (s == 8) || (s == 9) || (s == 12) || (s == 13)
  | 13 => (s == 0) || (s == 1) || (s == 2) || (s == 3)
  | 14 => (s == 2) || (s == 4)
  | 15 => (s == 2) || (s == 4) || (s == 8) || (s == 13)
  | 16 => (s == 2) || (s == 4)
  | 17 => (s == 2) || (s == 9)
  | 18 => (s == 2) || (s == 4) || (s == 9) || (s == 10)
  | 19 => (s == 2)
  | 20 => (s == 2) || (s == 3)
  | 21 => (s == 2) || (s == 4) || (s == 12)
  | 22 => (s == 10) || (s == 14)
  | 23 => (s == 0) || (s == 1) || (s == 2) || (s == 3) || (s == 4) || (s == 8) || (s == 10) || (s == 12) || (s == 13) || (s == 15)
  | 24 => (s == 2) || (s == 8)
  | 25 => (s == 2) || (s == 3)
  | 26 => (s == 2)
  | 27 => (s == 2)
  | _ => false
def isAux (q s : Nat) : Bool :=
  match q with
  | 1 => (s == 0) || (s == 2)
  | 2 => (s == 0)
  | 3 => (s == 0)
  | 4 => (s == 0) || (s == 1) || (s == 2)
  | _ => false
def isBoot (q s : Nat) : Bool :=
  match q with
  | 7 => (s == 0) || (s == 5) || (s == 6) || (s == 7)
  | 8 => (s == 1) || (s == 2) || (s == 3) || (s == 4)
  | 9 => (s == 1) || (s == 2) || (s == 3) || (s == 4)
  | 10 => (s == 1) || (s == 3)
  | 11 => (s == 1) || (s == 2) || (s == 4)
  | 12 => (s == 1) || (s == 2) || (s == 4)
  | _ => false
def noAvoid : SlotPred := fun _ _ => false

def checkSlotAt (q s : Nat) : Bool :=
  let c := isCore q s
  let a := isAux q s
  let b := isBoot q s
  let defd := (tmStep q s).isSome
  let cnt := (if c then 1 else 0) + (if a then 1 else 0) + (if b then 1 else 0)
  if defd then cnt == 1 else cnt == 0

def checkRowPartition (q : Nat) : Nat → Bool
  | 0 => true
  | s + 1 => checkSlotAt q s && checkRowPartition q s

def checkAllPartition (M : Nat) : Nat → Bool
  | 0 => true
  | q + 1 => checkRowPartition q M && checkAllPartition M q

def checkAllCoreTransitions : Bool :=
  (tmStep 0 0 == some (1, Dir.R, 1)) &&
  (tmStep 0 8 == some (2, Dir.R, 0)) &&
  (tmStep 0 15 == some (1, Dir.L, 7)) &&
  (tmStep 5 0 == some (2, Dir.R, 6)) &&
  (tmStep 5 1 == some (2, Dir.R, 20)) &&
  (tmStep 5 2 == some (2, Dir.R, 5)) &&
  (tmStep 5 3 == some (2, Dir.R, 5)) &&
  (tmStep 5 4 == some (4, Dir.R, 5)) &&
  (tmStep 5 13 == some (4, Dir.R, 19)) &&
  (tmStep 6 0 == some (3, Dir.L, 7)) &&
  (tmStep 7 1 == some (1, Dir.L, 7)) &&
  (tmStep 7 2 == some (2, Dir.L, 7)) &&
  (tmStep 7 3 == some (3, Dir.L, 7)) &&
  (tmStep 7 4 == some (4, Dir.L, 7)) &&
  (tmStep 7 10 == some (10, Dir.R, 21)) &&
  (tmStep 7 11 == some (12, Dir.R, 19)) &&
  (tmStep 7 12 == some (12, Dir.L, 7)) &&
  (tmStep 7 13 == some (13, Dir.L, 7)) &&
  (tmStep 7 14 == some (14, Dir.R, 21)) &&
  (tmStep 7 15 == some (15, Dir.L, 15)) &&
  (tmStep 10 2 == some (2, Dir.R, 10)) &&
  (tmStep 10 4 == some (4, Dir.R, 10)) &&
  (tmStep 10 8 == some (8, Dir.L, 17)) &&
  (tmStep 10 9 == some (9, Dir.R, 10)) &&
  (tmStep 10 12 == some (12, Dir.R, 10)) &&
  (tmStep 10 13 == some (2, Dir.R, 24)) &&
  (tmStep 13 0 == some (0, Dir.L, 14)) &&
  (tmStep 13 1 == some (4, Dir.R, 13)) &&
  (tmStep 13 2 == some (4, Dir.R, 13)) &&
  (tmStep 13 3 == some (4, Dir.R, 13)) &&
  (tmStep 14 2 == some (8, Dir.L, 15)) &&
  (tmStep 14 4 == some (0, Dir.L, 14)) &&
  (tmStep 15 2 == some (2, Dir.L, 15)) &&
  (tmStep 15 4 == some (9, Dir.L, 16)) &&
  (tmStep 15 8 == some (8, Dir.L, 15)) &&
  (tmStep 15 13 == some (2, Dir.R, 24)) &&
  (tmStep 16 2 == some (2, Dir.L, 16)) &&
  (tmStep 16 4 == some (10, Dir.R, 10)) &&
  (tmStep 17 2 == some (8, Dir.L, 18)) &&
  (tmStep 17 9 == some (11, Dir.R, 0)) &&
  (tmStep 18 2 == some (2, Dir.L, 18)) &&
  (tmStep 18 4 == some (4, Dir.L, 18)) &&
  (tmStep 18 9 == some (9, Dir.L, 18)) &&
  (tmStep 18 10 == some (4, Dir.L, 16)) &&
  (tmStep 19 2 == some (13, Dir.R, 5)) &&
  (tmStep 20 2 == some (1, Dir.R, 5)) &&
  (tmStep 20 3 == some (1, Dir.R, 5)) &&
  (tmStep 21 2 == some (14, Dir.R, 10)) &&
  (tmStep 21 4 == some (10, Dir.L, 22)) &&
  (tmStep 21 12 == some (4, Dir.L, 22)) &&
  (tmStep 22 10 == some (4, Dir.R, 23)) &&
  (tmStep 22 14 == some (2, Dir.L, 22)) &&
  (tmStep 23 0 == some (2, Dir.L, 7)) &&
  (tmStep 23 1 == some (2, Dir.R, 25)) &&
  (tmStep 23 2 == some (2, Dir.R, 23)) &&
  (tmStep 23 3 == some (3, Dir.R, 23)) &&
  (tmStep 23 4 == some (4, Dir.R, 23)) &&
  (tmStep 23 8 == some (8, Dir.R, 23)) &&
  (tmStep 23 10 == some (10, Dir.R, 23)) &&
  (tmStep 23 12 == some (12, Dir.R, 5)) &&
  (tmStep 23 13 == some (4, Dir.R, 13)) &&
  (tmStep 23 15 == some (8, Dir.R, 26)) &&
  (tmStep 24 2 == some (13, Dir.R, 23)) &&
  (tmStep 24 8 == some (8, Dir.L, 27)) &&
  (tmStep 25 2 == some (1, Dir.R, 23)) &&
  (tmStep 25 3 == some (15, Dir.R, 23)) &&
  (tmStep 26 2 == some (15, Dir.R, 23)) &&
  (tmStep 27 2 == some (13, Dir.R, 0))

theorem exact_instruction_count : definedCount tmStep 16 28 = 95 := rfl
theorem canonical_1RB : tmStep 0 0 = some (1, Dir.R, 1) := rfl
theorem halt_slot_undefined : tmStep 14 0 = none := rfl
theorem slot_partition_disjoint : checkAllPartition 16 28 = true := rfl
theorem core_rules_exact : checkAllCoreTransitions = true := rfl

theorem strict_tnf_prefix_400 : runNCheckTNFPrefix tmStep 400 ⟨0, [], 0, []⟩ [0] [0] = true := rfl

private def blank_boot_exact_no_blanking_cfg1 : Config := ⟨4, [0, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 0, [2, 2]⟩
private def blank_boot_exact_no_blanking_cfg2 : Config := ⟨7, [2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg3 : Config := ⟨7, [2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg4 : Config := ⟨7, [6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 7, [4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg5 : Config := ⟨10, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 7, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 4, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg6 : Config := ⟨11, [2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg7 : Config := ⟨10, [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 7, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg8 : Config := ⟨11, [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg9 : Config := ⟨10, [2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 7, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg10 : Config := ⟨7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 7, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg11 : Config := ⟨7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg12 : Config := ⟨10, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 7, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg13 : Config := ⟨11, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg14 : Config := ⟨7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg15 : Config := ⟨10, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 4, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg16 : Config := ⟨11, [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 4, [4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg17 : Config := ⟨7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5], 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩
private def blank_boot_exact_no_blanking_cfg18 : Config := ⟨12, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 4, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩

private theorem blank_boot_exact_no_blanking_c0 :
    runNAvoidNonBlank tmStep noAvoid 250 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg1 := rfl
private theorem blank_boot_exact_no_blanking_c1 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg1 =
    some blank_boot_exact_no_blanking_cfg2 := rfl
private theorem blank_boot_exact_no_blanking_c2 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg2 =
    some blank_boot_exact_no_blanking_cfg3 := rfl
private theorem blank_boot_exact_no_blanking_c3 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg3 =
    some blank_boot_exact_no_blanking_cfg4 := rfl
private theorem blank_boot_exact_no_blanking_c4 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg4 =
    some blank_boot_exact_no_blanking_cfg5 := rfl
private theorem blank_boot_exact_no_blanking_c5 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg5 =
    some blank_boot_exact_no_blanking_cfg6 := rfl
private theorem blank_boot_exact_no_blanking_c6 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg6 =
    some blank_boot_exact_no_blanking_cfg7 := rfl
private theorem blank_boot_exact_no_blanking_c7 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg7 =
    some blank_boot_exact_no_blanking_cfg8 := rfl
private theorem blank_boot_exact_no_blanking_c8 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg8 =
    some blank_boot_exact_no_blanking_cfg9 := rfl
private theorem blank_boot_exact_no_blanking_c9 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg9 =
    some blank_boot_exact_no_blanking_cfg10 := rfl
private theorem blank_boot_exact_no_blanking_c10 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg10 =
    some blank_boot_exact_no_blanking_cfg11 := rfl
private theorem blank_boot_exact_no_blanking_c11 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg11 =
    some blank_boot_exact_no_blanking_cfg12 := rfl
private theorem blank_boot_exact_no_blanking_c12 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg12 =
    some blank_boot_exact_no_blanking_cfg13 := rfl
private theorem blank_boot_exact_no_blanking_c13 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg13 =
    some blank_boot_exact_no_blanking_cfg14 := rfl
private theorem blank_boot_exact_no_blanking_c14 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg14 =
    some blank_boot_exact_no_blanking_cfg15 := rfl
private theorem blank_boot_exact_no_blanking_c15 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg15 =
    some blank_boot_exact_no_blanking_cfg16 := rfl
private theorem blank_boot_exact_no_blanking_c16 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg16 =
    some blank_boot_exact_no_blanking_cfg17 := rfl
private theorem blank_boot_exact_no_blanking_c17 :
    runNAvoidNonBlank tmStep noAvoid 250 blank_boot_exact_no_blanking_cfg17 =
    some blank_boot_exact_no_blanking_cfg18 := rfl
private theorem blank_boot_exact_no_blanking_c18 :
    runNAvoidNonBlank tmStep noAvoid 143 blank_boot_exact_no_blanking_cfg18 =
    some ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ := rfl

private theorem blank_boot_exact_no_blanking_p1 :
    runNAvoidNonBlank tmStep noAvoid 500 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg2 :=
  runNAvoidNonBlank_chain (rfl : 500 = 250 + 250) blank_boot_exact_no_blanking_c0 blank_boot_exact_no_blanking_c1
private theorem blank_boot_exact_no_blanking_p2 :
    runNAvoidNonBlank tmStep noAvoid 750 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg3 :=
  runNAvoidNonBlank_chain (rfl : 750 = 500 + 250) blank_boot_exact_no_blanking_p1 blank_boot_exact_no_blanking_c2
private theorem blank_boot_exact_no_blanking_p3 :
    runNAvoidNonBlank tmStep noAvoid 1000 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg4 :=
  runNAvoidNonBlank_chain (rfl : 1000 = 750 + 250) blank_boot_exact_no_blanking_p2 blank_boot_exact_no_blanking_c3
private theorem blank_boot_exact_no_blanking_p4 :
    runNAvoidNonBlank tmStep noAvoid 1250 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg5 :=
  runNAvoidNonBlank_chain (rfl : 1250 = 1000 + 250) blank_boot_exact_no_blanking_p3 blank_boot_exact_no_blanking_c4
private theorem blank_boot_exact_no_blanking_p5 :
    runNAvoidNonBlank tmStep noAvoid 1500 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg6 :=
  runNAvoidNonBlank_chain (rfl : 1500 = 1250 + 250) blank_boot_exact_no_blanking_p4 blank_boot_exact_no_blanking_c5
private theorem blank_boot_exact_no_blanking_p6 :
    runNAvoidNonBlank tmStep noAvoid 1750 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg7 :=
  runNAvoidNonBlank_chain (rfl : 1750 = 1500 + 250) blank_boot_exact_no_blanking_p5 blank_boot_exact_no_blanking_c6
private theorem blank_boot_exact_no_blanking_p7 :
    runNAvoidNonBlank tmStep noAvoid 2000 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg8 :=
  runNAvoidNonBlank_chain (rfl : 2000 = 1750 + 250) blank_boot_exact_no_blanking_p6 blank_boot_exact_no_blanking_c7
private theorem blank_boot_exact_no_blanking_p8 :
    runNAvoidNonBlank tmStep noAvoid 2250 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg9 :=
  runNAvoidNonBlank_chain (rfl : 2250 = 2000 + 250) blank_boot_exact_no_blanking_p7 blank_boot_exact_no_blanking_c8
private theorem blank_boot_exact_no_blanking_p9 :
    runNAvoidNonBlank tmStep noAvoid 2500 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg10 :=
  runNAvoidNonBlank_chain (rfl : 2500 = 2250 + 250) blank_boot_exact_no_blanking_p8 blank_boot_exact_no_blanking_c9
private theorem blank_boot_exact_no_blanking_p10 :
    runNAvoidNonBlank tmStep noAvoid 2750 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg11 :=
  runNAvoidNonBlank_chain (rfl : 2750 = 2500 + 250) blank_boot_exact_no_blanking_p9 blank_boot_exact_no_blanking_c10
private theorem blank_boot_exact_no_blanking_p11 :
    runNAvoidNonBlank tmStep noAvoid 3000 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg12 :=
  runNAvoidNonBlank_chain (rfl : 3000 = 2750 + 250) blank_boot_exact_no_blanking_p10 blank_boot_exact_no_blanking_c11
private theorem blank_boot_exact_no_blanking_p12 :
    runNAvoidNonBlank tmStep noAvoid 3250 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg13 :=
  runNAvoidNonBlank_chain (rfl : 3250 = 3000 + 250) blank_boot_exact_no_blanking_p11 blank_boot_exact_no_blanking_c12
private theorem blank_boot_exact_no_blanking_p13 :
    runNAvoidNonBlank tmStep noAvoid 3500 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg14 :=
  runNAvoidNonBlank_chain (rfl : 3500 = 3250 + 250) blank_boot_exact_no_blanking_p12 blank_boot_exact_no_blanking_c13
private theorem blank_boot_exact_no_blanking_p14 :
    runNAvoidNonBlank tmStep noAvoid 3750 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg15 :=
  runNAvoidNonBlank_chain (rfl : 3750 = 3500 + 250) blank_boot_exact_no_blanking_p13 blank_boot_exact_no_blanking_c14
private theorem blank_boot_exact_no_blanking_p15 :
    runNAvoidNonBlank tmStep noAvoid 4000 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg16 :=
  runNAvoidNonBlank_chain (rfl : 4000 = 3750 + 250) blank_boot_exact_no_blanking_p14 blank_boot_exact_no_blanking_c15
private theorem blank_boot_exact_no_blanking_p16 :
    runNAvoidNonBlank tmStep noAvoid 4250 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg17 :=
  runNAvoidNonBlank_chain (rfl : 4250 = 4000 + 250) blank_boot_exact_no_blanking_p15 blank_boot_exact_no_blanking_c16
private theorem blank_boot_exact_no_blanking_p17 :
    runNAvoidNonBlank tmStep noAvoid 4500 ⟨0, [], 0, []⟩ =
    some blank_boot_exact_no_blanking_cfg18 :=
  runNAvoidNonBlank_chain (rfl : 4500 = 4250 + 250) blank_boot_exact_no_blanking_p16 blank_boot_exact_no_blanking_c17
theorem blank_boot_exact_no_blanking :
    runNAvoidNonBlank tmStep noAvoid 4643 ⟨0, [], 0, []⟩ =
    some ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ :=
  runNAvoidNonBlank_chain (rfl : 4643 = 4500 + 143) blank_boot_exact_no_blanking_p17 blank_boot_exact_no_blanking_c18

private def core_cut_bonus_and_threshold_edge_no_boot_cfg1 : Config := ⟨7, [2, 2, 2, 2, 2, 2, 14, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 13, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2]⟩
private def core_cut_bonus_and_threshold_edge_no_boot_cfg2 : Config := ⟨10, [2, 2, 2, 2, 14, 14, 14, 14, 14, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2, 2, 2, 13, 2, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2]⟩
private def core_cut_bonus_and_threshold_edge_no_boot_cfg3 : Config := ⟨10, [2, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [2, 2, 2, 2, 2, 13, 2, 2, 1, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2]⟩
private def core_cut_bonus_and_threshold_edge_no_boot_cfg4 : Config := ⟨23, [2, 2, 2, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [2, 2, 2, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 2, 2, 1, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩
private def core_cut_bonus_and_threshold_edge_no_boot_cfg5 : Config := ⟨10, [2, 2, 2, 2, 2, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [2, 2, 2, 2, 4, 2, 2, 13, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2]⟩
private def core_cut_bonus_and_threshold_edge_no_boot_cfg6 : Config := ⟨10, [2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [13, 2, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2]⟩
private def core_cut_bonus_and_threshold_edge_no_boot_cfg7 : Config := ⟨23, [2, 1, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [3, 2, 2, 2, 2, 2, 2, 2, 2]⟩
private def core_cut_bonus_and_threshold_edge_no_boot_cfg8 : Config := ⟨23, [2, 2, 2, 2, 2, 2, 2, 2, 15, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [2, 2]⟩

private theorem core_cut_bonus_and_threshold_edge_no_boot_c0 :
    runNAvoidNonBlank tmStep isBoot 250 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg1 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c1 :
    runNAvoidNonBlank tmStep isBoot 250 core_cut_bonus_and_threshold_edge_no_boot_cfg1 =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg2 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c2 :
    runNAvoidNonBlank tmStep isBoot 250 core_cut_bonus_and_threshold_edge_no_boot_cfg2 =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg3 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c3 :
    runNAvoidNonBlank tmStep isBoot 250 core_cut_bonus_and_threshold_edge_no_boot_cfg3 =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg4 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c4 :
    runNAvoidNonBlank tmStep isBoot 250 core_cut_bonus_and_threshold_edge_no_boot_cfg4 =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg5 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c5 :
    runNAvoidNonBlank tmStep isBoot 250 core_cut_bonus_and_threshold_edge_no_boot_cfg5 =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg6 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c6 :
    runNAvoidNonBlank tmStep isBoot 250 core_cut_bonus_and_threshold_edge_no_boot_cfg6 =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg7 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c7 :
    runNAvoidNonBlank tmStep isBoot 250 core_cut_bonus_and_threshold_edge_no_boot_cfg7 =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg8 := rfl
private theorem core_cut_bonus_and_threshold_edge_no_boot_c8 :
    runNAvoidNonBlank tmStep isBoot 201 core_cut_bonus_and_threshold_edge_no_boot_cfg8 =
    some ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ := rfl

private theorem core_cut_bonus_and_threshold_edge_no_boot_p1 :
    runNAvoidNonBlank tmStep isBoot 500 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg2 :=
  runNAvoidNonBlank_chain (rfl : 500 = 250 + 250) core_cut_bonus_and_threshold_edge_no_boot_c0 core_cut_bonus_and_threshold_edge_no_boot_c1
private theorem core_cut_bonus_and_threshold_edge_no_boot_p2 :
    runNAvoidNonBlank tmStep isBoot 750 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg3 :=
  runNAvoidNonBlank_chain (rfl : 750 = 500 + 250) core_cut_bonus_and_threshold_edge_no_boot_p1 core_cut_bonus_and_threshold_edge_no_boot_c2
private theorem core_cut_bonus_and_threshold_edge_no_boot_p3 :
    runNAvoidNonBlank tmStep isBoot 1000 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg4 :=
  runNAvoidNonBlank_chain (rfl : 1000 = 750 + 250) core_cut_bonus_and_threshold_edge_no_boot_p2 core_cut_bonus_and_threshold_edge_no_boot_c3
private theorem core_cut_bonus_and_threshold_edge_no_boot_p4 :
    runNAvoidNonBlank tmStep isBoot 1250 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg5 :=
  runNAvoidNonBlank_chain (rfl : 1250 = 1000 + 250) core_cut_bonus_and_threshold_edge_no_boot_p3 core_cut_bonus_and_threshold_edge_no_boot_c4
private theorem core_cut_bonus_and_threshold_edge_no_boot_p5 :
    runNAvoidNonBlank tmStep isBoot 1500 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg6 :=
  runNAvoidNonBlank_chain (rfl : 1500 = 1250 + 250) core_cut_bonus_and_threshold_edge_no_boot_p4 core_cut_bonus_and_threshold_edge_no_boot_c5
private theorem core_cut_bonus_and_threshold_edge_no_boot_p6 :
    runNAvoidNonBlank tmStep isBoot 1750 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg7 :=
  runNAvoidNonBlank_chain (rfl : 1750 = 1500 + 250) core_cut_bonus_and_threshold_edge_no_boot_p5 core_cut_bonus_and_threshold_edge_no_boot_c6
private theorem core_cut_bonus_and_threshold_edge_no_boot_p7 :
    runNAvoidNonBlank tmStep isBoot 2000 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_cut_bonus_and_threshold_edge_no_boot_cfg8 :=
  runNAvoidNonBlank_chain (rfl : 2000 = 1750 + 250) core_cut_bonus_and_threshold_edge_no_boot_p6 core_cut_bonus_and_threshold_edge_no_boot_c7
theorem core_cut_bonus_and_threshold_edge_no_boot :
    runNAvoidNonBlank tmStep isBoot 2201 ⟨14, [2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ :=
  runNAvoidNonBlank_chain (rfl : 2201 = 2000 + 201) core_cut_bonus_and_threshold_edge_no_boot_p7 core_cut_bonus_and_threshold_edge_no_boot_c8

private def core_terminating_seed_to_last_S_no_boot_no_blanking_cfg1 : Config := ⟨17, [9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 10, 4], 2, [8, 8, 8, 8, 8, 8, 8, 8, 8, 8]⟩
private def core_terminating_seed_to_last_S_no_boot_no_blanking_cfg2 : Config := ⟨5, [2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 4, 4, 12, 4, 4, 4, 4, 4, 4, 4, 4, 10, 4, 4], 2, [2, 2, 2, 2, 2, 2, 3]⟩
private def core_terminating_seed_to_last_S_no_boot_no_blanking_cfg3 : Config := ⟨7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 4, 4, 4, 4, 4, 12, 4, 4, 4, 4, 4, 10, 4, 4, 4, 4, 4], 2, [3]⟩
private def core_terminating_seed_to_last_S_no_boot_no_blanking_cfg4 : Config := ⟨5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 4, 4, 4, 4, 4, 4, 4, 4, 12, 4, 4, 10, 4, 4, 4, 4, 4, 4, 4, 4], 2, [2, 2, 2, 2, 3]⟩
private def core_terminating_seed_to_last_S_no_boot_no_blanking_cfg5 : Config := ⟨13, [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]⟩

private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_c0 :
    runNAvoidNonBlank tmStep isBoot 250 ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg1 := rfl
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_c1 :
    runNAvoidNonBlank tmStep isBoot 250 core_terminating_seed_to_last_S_no_boot_no_blanking_cfg1 =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg2 := rfl
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_c2 :
    runNAvoidNonBlank tmStep isBoot 250 core_terminating_seed_to_last_S_no_boot_no_blanking_cfg2 =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg3 := rfl
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_c3 :
    runNAvoidNonBlank tmStep isBoot 250 core_terminating_seed_to_last_S_no_boot_no_blanking_cfg3 =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg4 := rfl
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_c4 :
    runNAvoidNonBlank tmStep isBoot 250 core_terminating_seed_to_last_S_no_boot_no_blanking_cfg4 =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg5 := rfl
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_c5 :
    runNAvoidNonBlank tmStep isBoot 88 core_terminating_seed_to_last_S_no_boot_no_blanking_cfg5 =
    some ⟨14, [], 4, []⟩ := rfl

private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_p1 :
    runNAvoidNonBlank tmStep isBoot 500 ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg2 :=
  runNAvoidNonBlank_chain (rfl : 500 = 250 + 250) core_terminating_seed_to_last_S_no_boot_no_blanking_c0 core_terminating_seed_to_last_S_no_boot_no_blanking_c1
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_p2 :
    runNAvoidNonBlank tmStep isBoot 750 ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg3 :=
  runNAvoidNonBlank_chain (rfl : 750 = 500 + 250) core_terminating_seed_to_last_S_no_boot_no_blanking_p1 core_terminating_seed_to_last_S_no_boot_no_blanking_c2
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_p3 :
    runNAvoidNonBlank tmStep isBoot 1000 ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg4 :=
  runNAvoidNonBlank_chain (rfl : 1000 = 750 + 250) core_terminating_seed_to_last_S_no_boot_no_blanking_p2 core_terminating_seed_to_last_S_no_boot_no_blanking_c3
private theorem core_terminating_seed_to_last_S_no_boot_no_blanking_p4 :
    runNAvoidNonBlank tmStep isBoot 1250 ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some core_terminating_seed_to_last_S_no_boot_no_blanking_cfg5 :=
  runNAvoidNonBlank_chain (rfl : 1250 = 1000 + 250) core_terminating_seed_to_last_S_no_boot_no_blanking_p3 core_terminating_seed_to_last_S_no_boot_no_blanking_c4
theorem core_terminating_seed_to_last_S_no_boot_no_blanking :
    runNAvoidNonBlank tmStep isBoot 1338 ⟨14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 2, []⟩ =
    some ⟨14, [], 4, []⟩ :=
  runNAvoidNonBlank_chain (rfl : 1338 = 1250 + 88) core_terminating_seed_to_last_S_no_boot_no_blanking_p4 core_terminating_seed_to_last_S_no_boot_no_blanking_c5

-- ==================== Universal forall-n Phase-0 Null-Pop & Blank-Tape Undefined HALT (BLB_i) ====================

theorem next_wipe_S_all_n (n : Nat) :
    runNAvoidNonBlank tmStep isBoot n ⟨14, rep 4 n, 4, []⟩ =
    some ⟨14, [], 4, []⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : runNAvoidNonBlank tmStep isBoot 1 ⟨14, rep 4 (k + 1), 4, []⟩ =
        some ⟨14, rep 4 k, 4, []⟩ := by
      cases k <;> rfl
    rw [runNAvoidNonBlank_split tmStep isBoot (k + 1) 1 k _ (by omega), h1]
    simp only [Option.bind]
    exact ih

theorem clean_blank_halt_from_last_S :
    (runNAvoid tmStep isBoot 1 ⟨14, [], 4, []⟩).bind (checkUndefHalt tmStep isBoot) =
    some ([], 0, []) := rfl

theorem clean_blank_halt_all_n (n : Nat) :
    ((runNAvoidNonBlank tmStep isBoot n ⟨14, rep 4 n, 4, []⟩).bind
      (runNAvoid tmStep isBoot 1)).bind (checkUndefHalt tmStep isBoot) =
    some ([], 0, []) := by
  rw [next_wipe_S_all_n n]
  exact clean_blank_halt_from_last_S

end BBi95_BM4_x6

#print axioms BBi95_BM4_x6.exact_instruction_count
#print axioms BBi95_BM4_x6.canonical_1RB
#print axioms BBi95_BM4_x6.halt_slot_undefined
#print axioms BBi95_BM4_x6.strict_tnf_prefix_400
#print axioms BBi95_BM4_x6.slot_partition_disjoint
#print axioms BBi95_BM4_x6.core_rules_exact
#print axioms BBi95_BM4_x6.blank_boot_exact_no_blanking
#print axioms BBi95_BM4_x6.core_cut_bonus_and_threshold_edge_no_boot
#print axioms BBi95_BM4_x6.core_terminating_seed_to_last_S_no_boot_no_blanking
#print axioms BBi95_BM4_x6.clean_blank_halt_all_n
