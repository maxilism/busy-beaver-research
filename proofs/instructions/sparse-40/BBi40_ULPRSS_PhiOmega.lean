-- maxilism | CC BY 4.0
-- Original 40-instruction ULPrSS table. The conjugate for literal ones is in consecutive-ones.json.
-- Zero external imports, zero sorry, zero axiom, zero native_decide.
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

namespace BBi40_ULPRSS_PhiOmega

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
    | 1 => some (1, Dir.R, 0)
    | 3 => some (1, Dir.L, 2)
    | 4 => some (4, Dir.R, 0)
    | _ => none
  | 1 =>
    match s with
    | 0 => some (0, Dir.L, 2)
    | 1 => some (5, Dir.R, 0)
    | 3 => some (4, Dir.L, 4)
    | 4 => some (3, Dir.R, 3)
    | _ => none
  | 2 =>
    match s with
    | 0 => some (0, Dir.R, 3)
    | 1 => some (1, Dir.L, 2)
    | 3 => some (4, Dir.R, 1)
    | 4 => some (4, Dir.L, 2)
    | 5 => some (1, Dir.R, 1)
    | 6 => some (4, Dir.L, 11)
    | _ => none
  | 3 =>
    match s with
    | 0 => some (2, Dir.L, 4)
    | 1 => some (1, Dir.R, 3)
    | 2 => some (3, Dir.L, 5)
    | 3 => some (4, Dir.L, 2)
    | 4 => some (4, Dir.R, 3)
    | _ => none
  | 4 =>
    match s with
    | 0 => some (0, Dir.R, 3)
    | 1 => some (1, Dir.L, 4)
    | 3 => some (4, Dir.R, 3)
    | 4 => some (4, Dir.L, 4)
    | 6 => some (4, Dir.L, 6)
    | _ => none
  | 5 =>
    match s with
    | 0 => some (3, Dir.L, 6)
    | 1 => some (3, Dir.L, 5)
    | 4 => some (0, Dir.L, 7)
    | _ => none
  | 6 =>
    match s with
    | 0 => some (3, Dir.R, 7)
    | 1 => some (5, Dir.R, 0)
    | 4 => some (4, Dir.L, 6)
    | _ => none
  | 7 =>
    match s with
    | 0 => some (0, Dir.L, 8)
    | 1 => some (3, Dir.L, 11)
    | 3 => some (3, Dir.R, 7)
    | 4 => some (4, Dir.R, 5)
    | _ => none
  | 8 =>
    match s with
    | 3 => some (0, Dir.R, 9)
    | _ => none
  | 9 =>
    match s with
    | 0 => some (4, Dir.R, 10)
    | _ => none
  | 10 =>
    match s with
    | 0 => some (1, Dir.R, 3)
    | _ => none
  | 11 =>
    match s with
    | 0 => some (0, Dir.R, 3)
    | 1 => some (3, Dir.L, 11)
    | 4 => some (6, Dir.R, 0)
    | _ => none
  | _ => none

def isCore (q s : Nat) : Bool :=
  match q with
  | 0 => (s == 0) || (s == 1) || (s == 3) || (s == 4)
  | 1 => (s == 0) || (s == 1) || (s == 3) || (s == 4)
  | 2 => (s == 1) || (s == 3) || (s == 4) || (s == 5) || (s == 6)
  | 3 => (s == 0) || (s == 1) || (s == 2) || (s == 3) || (s == 4)
  | 4 => (s == 0) || (s == 1) || (s == 3) || (s == 4) || (s == 6)
  | 5 => (s == 0) || (s == 1) || (s == 4)
  | 6 => (s == 1) || (s == 4)
  | 7 => (s == 1) || (s == 4)
  | 11 => (s == 0) || (s == 1) || (s == 4)
  | _ => false
def isAux (q s : Nat) : Bool :=
  match q with
  | 2 => (s == 0)
  | 7 => (s == 0)
  | 8 => (s == 3)
  | 9 => (s == 0)
  | 10 => (s == 0)
  | _ => false
def isBoot (q s : Nat) : Bool :=
  match q with
  | 6 => (s == 0)
  | 7 => (s == 3)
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
  (tmStep 0 1 == some (1, Dir.R, 0)) &&
  (tmStep 0 3 == some (1, Dir.L, 2)) &&
  (tmStep 0 4 == some (4, Dir.R, 0)) &&
  (tmStep 1 0 == some (0, Dir.L, 2)) &&
  (tmStep 1 1 == some (5, Dir.R, 0)) &&
  (tmStep 1 3 == some (4, Dir.L, 4)) &&
  (tmStep 1 4 == some (3, Dir.R, 3)) &&
  (tmStep 2 1 == some (1, Dir.L, 2)) &&
  (tmStep 2 3 == some (4, Dir.R, 1)) &&
  (tmStep 2 4 == some (4, Dir.L, 2)) &&
  (tmStep 2 5 == some (1, Dir.R, 1)) &&
  (tmStep 2 6 == some (4, Dir.L, 11)) &&
  (tmStep 3 0 == some (2, Dir.L, 4)) &&
  (tmStep 3 1 == some (1, Dir.R, 3)) &&
  (tmStep 3 2 == some (3, Dir.L, 5)) &&
  (tmStep 3 3 == some (4, Dir.L, 2)) &&
  (tmStep 3 4 == some (4, Dir.R, 3)) &&
  (tmStep 4 0 == some (0, Dir.R, 3)) &&
  (tmStep 4 1 == some (1, Dir.L, 4)) &&
  (tmStep 4 3 == some (4, Dir.R, 3)) &&
  (tmStep 4 4 == some (4, Dir.L, 4)) &&
  (tmStep 4 6 == some (4, Dir.L, 6)) &&
  (tmStep 5 0 == some (3, Dir.L, 6)) &&
  (tmStep 5 1 == some (3, Dir.L, 5)) &&
  (tmStep 5 4 == some (0, Dir.L, 7)) &&
  (tmStep 6 1 == some (5, Dir.R, 0)) &&
  (tmStep 6 4 == some (4, Dir.L, 6)) &&
  (tmStep 7 1 == some (3, Dir.L, 11)) &&
  (tmStep 7 4 == some (4, Dir.R, 5)) &&
  (tmStep 11 0 == some (0, Dir.R, 3)) &&
  (tmStep 11 1 == some (3, Dir.L, 11)) &&
  (tmStep 11 4 == some (6, Dir.R, 0))

theorem exact_instruction_count : definedCount tmStep 7 12 = 40 := rfl
theorem canonical_1RB : tmStep 0 0 = some (1, Dir.R, 1) := rfl
theorem halt_slot_undefined : tmStep 8 0 = none := rfl
theorem slot_partition_disjoint : checkAllPartition 7 12 = true := rfl
theorem core_rules_exact : checkAllCoreTransitions = true := rfl

theorem strict_tnf_all_visited : runNCheckTNF tmStep 12 7 150 ⟨0, [], 0, []⟩ [0] [0] = true := rfl

theorem blank_to_ctr1 :
    runNAvoid tmStep noAvoid 17 ⟨0, [], 0, []⟩ =
    some ⟨8, [3, 3, 3], 3, []⟩ := rfl

theorem ctr1_to_ctr2_no_boot :
    runNAvoid tmStep isBoot 13 ⟨8, [3, 3, 3], 3, []⟩ =
    some ⟨8, [3, 3], 3, [0, 0, 3, 3]⟩ := rfl

theorem ctr2_to_ctr3_no_boot :
    runNAvoid tmStep isBoot 103 ⟨8, [3, 3], 3, [0, 0, 3, 3]⟩ =
    some ⟨8, [3], 3, [0, 0, 3, 3, 3, 3, 3, 3]⟩ := rfl

theorem ctr3_to_pass2_S0_no_boot :
    runNAvoid tmStep isBoot 94 ⟨8, [3], 3, [0, 0, 3, 3, 3, 3, 3, 3]⟩ =
    some ⟨5, [4, 4, 4, 4, 4, 1, 4, 0, 3], 4, [3]⟩ := rfl

-- ==================== Universal forall-(m, K) Shifted-Left-Wall Reflector & Clean HALT ====================

def wallLeft (m : Nat) : List Nat := pushTrim 0 (rep 3 m)

theorem p_scan_O_right (k : Nat) (l r : List Nat) (endSym : Nat) :
    runNAvoid tmStep isBoot (k + 2) ⟨3, l, 4, 1 :: (rep 4 k ++ endSym :: r)⟩ =
    some ⟨3, rep 4 k ++ 1 :: 4 :: l, endSym, r⟩ := by
  have h0 : runNAvoid tmStep isBoot 2 ⟨3, l, 4, 1 :: (rep 4 k ++ endSym :: r)⟩ =
      match k with
      | 0 => some ⟨3, 1 :: 4 :: l, endSym, r⟩
      | j + 1 => some ⟨3, 1 :: 4 :: l, 4, rep 4 j ++ endSym :: r⟩ := by
    cases k <;> rfl
  rw [runNAvoid_split tmStep isBoot (k + 2) 2 k _ (by omega), h0]
  cases k with
  | zero => rfl
  | succ j =>
    simp only [Option.bind]
    have hloop : ∀ (t : Nat) (acc : List Nat),
        runNAvoid tmStep isBoot (t + 1) ⟨3, acc, 4, rep 4 t ++ endSym :: r⟩ =
        some ⟨3, rep 4 (t + 1) ++ acc, endSym, r⟩ := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ t ih =>
        intro acc
        have ha : runNAvoid tmStep isBoot 1 ⟨3, acc, 4, rep 4 (t + 1) ++ endSym :: r⟩ =
            some ⟨3, 4 :: acc, 4, rep 4 t ++ endSym :: r⟩ := rfl
        rw [runNAvoid_split tmStep isBoot (t + 1 + 1) 1 (t + 1) _ (by omega), ha]
        simp only [Option.bind]
        rw [ih (4 :: acc), rep_append_cons]
    exact hloop j (1 :: 4 :: l)

theorem p_scan_O_right_end (k : Nat) (l : List Nat) :
    runNAvoid tmStep isBoot (k + 2) ⟨3, l, 4, 1 :: rep 4 k⟩ =
    some ⟨3, rep 4 k ++ 1 :: 4 :: l, 0, []⟩ := by
  have h0 : runNAvoid tmStep isBoot 2 ⟨3, l, 4, 1 :: rep 4 k⟩ =
      match k with
      | 0 => some ⟨3, 1 :: 4 :: l, 0, []⟩
      | j + 1 => some ⟨3, 1 :: 4 :: l, 4, rep 4 j⟩ := by
    cases k <;> rfl
  rw [runNAvoid_split tmStep isBoot (k + 2) 2 k _ (by omega), h0]
  cases k with
  | zero => rfl
  | succ j =>
    simp only [Option.bind]
    have hloop : ∀ (t : Nat) (acc : List Nat),
        runNAvoid tmStep isBoot (t + 1) ⟨3, acc, 4, rep 4 t⟩ =
        some ⟨3, rep 4 (t + 1) ++ acc, 0, []⟩ := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ t ih =>
        intro acc
        have ha : runNAvoid tmStep isBoot 1 ⟨3, acc, 4, rep 4 (t + 1)⟩ =
            some ⟨3, 4 :: acc, 4, rep 4 t⟩ := rfl
        rw [runNAvoid_split tmStep isBoot (t + 1 + 1) 1 (t + 1) _ (by omega), ha]
        simp only [Option.bind]
        rw [ih (4 :: acc), rep_append_cons]
    exact hloop j (1 :: 4 :: l)

theorem lscan_left_to_wall (k m : Nat) (r : List Nat) :
    runNAvoid tmStep isBoot (k + 4) ⟨3, rep 4 k ++ 1 :: 4 :: wallLeft m, 3, r⟩ =
    some ⟨3, wallLeft m, 4, 1 :: (rep 4 (k + 1) ++ r)⟩ := by
  have h1 : runNAvoid tmStep isBoot 1 ⟨3, rep 4 k ++ 1 :: 4 :: wallLeft m, 3, r⟩ =
      match k with
      | 0 => some ⟨2, 4 :: wallLeft m, 1, 4 :: r⟩
      | j + 1 => some ⟨2, rep 4 j ++ 1 :: 4 :: wallLeft m, 4, 4 :: r⟩ := by
    cases k <;> rfl
  rw [runNAvoid_split tmStep isBoot (k + 4) 1 (k + 3) _ (by omega), h1]
  have hturn : ∀ (acc : List Nat),
      runNAvoid tmStep isBoot 3 ⟨2, 4 :: wallLeft m, 1, acc⟩ =
      some ⟨3, wallLeft m, 4, 1 :: acc⟩ := by
    intro acc; cases m <;> rfl
  cases k with
  | zero =>
    simp only [Option.bind]
    exact hturn (4 :: r)
  | succ j =>
    simp only [Option.bind]
    have hloop : ∀ (t : Nat) (acc : List Nat),
        runNAvoid tmStep isBoot (t + 1) ⟨2, rep 4 t ++ 1 :: 4 :: wallLeft m, 4, acc⟩ =
        some ⟨2, 4 :: wallLeft m, 1, rep 4 (t + 1) ++ acc⟩ := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ t ih =>
        intro acc
        have ha : runNAvoid tmStep isBoot 1 ⟨2, rep 4 (t + 1) ++ 1 :: 4 :: wallLeft m, 4, acc⟩ =
            some ⟨2, rep 4 t ++ 1 :: 4 :: wallLeft m, 4, 4 :: acc⟩ := rfl
        rw [runNAvoid_split tmStep isBoot (t + 1 + 1) 1 (t + 1) _ (by omega), ha]
        simp only [Option.bind]
        rw [ih (4 :: acc), rep_append_cons]
    rw [runNAvoid_split tmStep isBoot (j + 1 + 3) (j + 1) 3 _ (by omega), hloop j (4 :: r)]
    simp only [Option.bind]
    rw [hturn (rep 4 (j + 1) ++ 4 :: r), rep_append_cons]

theorem ret_pop_left_to_wall (k m : Nat) :
    runNAvoid tmStep isBoot (k + 4) ⟨3, rep 4 k ++ 1 :: 4 :: wallLeft m, 0, []⟩ =
    some ⟨3, wallLeft m, 4, 1 :: (rep 4 k ++ [2])⟩ := by
  have h1 : runNAvoid tmStep isBoot 1 ⟨3, rep 4 k ++ 1 :: 4 :: wallLeft m, 0, []⟩ =
      match k with
      | 0 => some ⟨4, 4 :: wallLeft m, 1, [2]⟩
      | j + 1 => some ⟨4, rep 4 j ++ 1 :: 4 :: wallLeft m, 4, [2]⟩ := by
    cases k <;> rfl
  rw [runNAvoid_split tmStep isBoot (k + 4) 1 (k + 3) _ (by omega), h1]
  have hturn : ∀ (acc : List Nat),
      runNAvoid tmStep isBoot 3 ⟨4, 4 :: wallLeft m, 1, acc⟩ =
      some ⟨3, wallLeft m, 4, 1 :: acc⟩ := by
    intro acc; cases m <;> rfl
  cases k with
  | zero =>
    simp only [Option.bind]
    exact hturn [2]
  | succ j =>
    simp only [Option.bind]
    have hloop : ∀ (t : Nat) (acc : List Nat),
        runNAvoid tmStep isBoot (t + 1) ⟨4, rep 4 t ++ 1 :: 4 :: wallLeft m, 4, acc⟩ =
        some ⟨4, 4 :: wallLeft m, 1, rep 4 (t + 1) ++ acc⟩ := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ t ih =>
        intro acc
        have ha : runNAvoid tmStep isBoot 1 ⟨4, rep 4 (t + 1) ++ 1 :: 4 :: wallLeft m, 4, acc⟩ =
            some ⟨4, rep 4 t ++ 1 :: 4 :: wallLeft m, 4, 4 :: acc⟩ := rfl
        rw [runNAvoid_split tmStep isBoot (t + 1 + 1) 1 (t + 1) _ (by omega), ha]
        simp only [Option.bind]
        rw [ih (4 :: acc), rep_append_cons]
    rw [runNAvoid_split tmStep isBoot (j + 1 + 3) (j + 1) 3 _ (by omega), hloop j [2]]
    simp only [Option.bind]
    exact hturn (rep 4 (j + 1) ++ [2])

def bounceSteps (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (2 * j + 6) + bounceSteps (j + 1) n

theorem bounce_all (n j m : Nat) :
    runNAvoid tmStep isBoot (bounceSteps j n)
      ⟨3, wallLeft m, 4, 1 :: (rep 4 j ++ rep 3 n)⟩ =
    some ⟨3, wallLeft m, 4, 1 :: rep 4 (j + n)⟩ := by
  induction n generalizing j with
  | zero =>
    simp [bounceSteps, runNAvoid, rep]
  | succ n ih =>
    simp only [bounceSteps]
    have hr : rep 3 (n + 1) = 3 :: rep 3 n := rfl
    rw [hr, runNAvoid_add]
    have h1 := p_scan_O_right j (wallLeft m) (rep 3 n) 3
    have h2 := lscan_left_to_wall j m (rep 3 n)
    rw [runNAvoid_split tmStep isBoot (2 * j + 6) (j + 2) (j + 4) _ (by omega), h1]
    simp only [Option.bind]
    rw [h2]
    have hidx : j + (n + 1) = (j + 1) + n := by omega
    rw [hidx]
    exact ih (j + 1)

theorem reflect_all_m_K (m K : Nat) :
    runNAvoid tmStep isBoot (8 + bounceSteps 1 K + (3 * K + 12))
      ⟨7, rep 3 (m + 1), 0, 0 :: rep 3 (K + 1)⟩ =
    some ⟨5, rep 4 K ++ 1 :: 4 :: wallLeft m, 4, [3]⟩ := by
  have hpre : runNAvoid tmStep isBoot 8
      ⟨7, rep 3 (m + 1), 0, 0 :: rep 3 (K + 1)⟩ =
      some ⟨3, wallLeft m, 4, 1 :: (rep 4 1 ++ rep 3 K)⟩ := by
    cases m <;> rfl
  have hb := bounce_all K 1 m
  have hfin : runNAvoid tmStep isBoot (3 * K + 12)
      ⟨3, wallLeft m, 4, 1 :: rep 4 (1 + K)⟩ =
      some ⟨5, rep 4 K ++ 1 :: 4 :: wallLeft m, 4, [3]⟩ := by
    have h0 : 1 + K = K + 1 := by omega
    rw [h0]
    have hp1 := p_scan_O_right_end (K + 1) (wallLeft m)
    have hret := ret_pop_left_to_wall (K + 1) m
    have hp2 := p_scan_O_right (K + 1) (wallLeft m) [] 2
    have hlast : runNAvoid tmStep isBoot 1
        ⟨3, rep 4 (K + 1) ++ 1 :: 4 :: wallLeft m, 2, []⟩ =
        some ⟨5, rep 4 K ++ 1 :: 4 :: wallLeft m, 4, [3]⟩ := rfl
    rw [runNAvoid_split tmStep isBoot (3 * K + 12) (K + 3) ((K + 5) + ((K + 3) + 1)) _ (by omega), hp1]
    simp only [Option.bind]
    rw [runNAvoid_add, hret]; simp only [Option.bind]
    rw [runNAvoid_add, hp2]; simp only [Option.bind]
    exact hlast
  rw [runNAvoid_add, runNAvoid_add, hpre]
  simp only [Option.bind]
  rw [hb]
  exact hfin

-- With no counter remaining, the undefined halt leaves K contiguous copies of symbol 3.
theorem clean_halt_all_K (K : Nat) :
    (runNAvoid tmStep isBoot 1 ⟨7, [], 0, 0 :: rep 3 K⟩).bind (checkUndefHalt tmStep isBoot) =
    some ([], 0, 0 :: 0 :: rep 3 K) := by
  cases K <;> rfl

end BBi40_ULPRSS_PhiOmega

#print axioms BBi40_ULPRSS_PhiOmega.exact_instruction_count
#print axioms BBi40_ULPRSS_PhiOmega.canonical_1RB
#print axioms BBi40_ULPRSS_PhiOmega.halt_slot_undefined
#print axioms BBi40_ULPRSS_PhiOmega.strict_tnf_all_visited
#print axioms BBi40_ULPRSS_PhiOmega.slot_partition_disjoint
#print axioms BBi40_ULPRSS_PhiOmega.core_rules_exact
#print axioms BBi40_ULPRSS_PhiOmega.blank_to_ctr1
#print axioms BBi40_ULPRSS_PhiOmega.ctr1_to_ctr2_no_boot
#print axioms BBi40_ULPRSS_PhiOmega.ctr2_to_ctr3_no_boot
#print axioms BBi40_ULPRSS_PhiOmega.ctr3_to_pass2_S0_no_boot
#print axioms BBi40_ULPRSS_PhiOmega.reflect_all_m_K
#print axioms BBi40_ULPRSS_PhiOmega.clean_halt_all_K
