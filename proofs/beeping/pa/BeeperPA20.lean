-- maxilism | CC BY 4.0
-- zero-import Lean 4.36.0 certificate (bin_pa20_m20 + bin_pa21_state).
-- Zero external imports, zero sorry, zero axiom, zero native_decide.
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

namespace BeeperPA20

inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr

abbrev StepFn   := Nat → Bool → Option (Bool × Dir × Option Nat)
abbrev SlotPred := Nat → Bool → Bool
abbrev WinSpec  := Nat × Nat × List Bool × Nat × Option Nat × List Bool × Nat

structure Config where
  q : Nat
  left : List Bool
  cur : Bool
  right : List Bool
  deriving DecidableEq, Repr

def listGet : List Bool → Nat → Bool
  | b :: _, 0 => b
  | _ :: tl, n + 1 => listGet tl n
  | [], _ => false

def listSet : List Bool → Nat → Bool → List Bool
  | _ :: tl, 0, v => v :: tl
  | b :: tl, n + 1, v => b :: listSet tl n v
  | [], _, _ => []

def checkTotal (step : StepFn) : Nat → Bool
  | 0 => true
  | n + 1 =>
    match step n false, step n true with
    | some _, some _ => checkTotal step n
    | _, _ => false

def countHalts (step : StepFn) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let c0 := match step n false with | some (_, _, none) => 1 | _ => 0
    let c1 := match step n true  with | some (_, _, none) => 1 | _ => 0
    c0 + c1 + countHalts step n

def evalWinCount (step : StepFn) (isMark : SlotPred) (len : Nat) :
    Nat → Nat → Nat → List Bool → Nat → Option (Nat × Option Nat × List Bool × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, q, h, bits, cnt =>
    let b := listGet bits h
    let cnt' := if isMark q b then cnt + 1 else cnt
    match step q b with
    | none => none
    | some (w, d, nq?) =>
      let bits' := listSet bits h w
      match nq? with
      | none => some (0, none, bits', cnt')
      | some nq =>
        match d with
        | Dir.L =>
          if h == 0 then some (1, some nq, bits', cnt')
          else evalWinCount step isMark len fuel nq (h - 1) bits' cnt'
        | Dir.R =>
          if h + 1 == len then some (2, some nq, bits', cnt')
          else evalWinCount step isMark len fuel nq (h + 1) bits' cnt'

def checkWinAvoid (step : StepFn) (isAvoid : SlotPred) (spec : WinSpec) : Bool :=
  let (q0, h0, inBits, wantOut, wantEnd?, wantBits, fuel) := spec
  match evalWinCount step isAvoid inBits.length fuel q0 h0 inBits 0 with
  | none => false
  | some (outCode, endQ?, outBits, cnt) =>
    (cnt == 0) && (outCode == wantOut) && (endQ? == wantEnd?) && (outBits == wantBits)

def checkWinMarkCount (step : StepFn) (isMark : SlotPred) (wantCnt : Nat) (spec : WinSpec) : Bool :=
  let (q0, h0, inBits, wantOut, wantEnd?, wantBits, fuel) := spec
  match evalWinCount step isMark inBits.length fuel q0 h0 inBits 0 with
  | none => false
  | some (outCode, endQ?, outBits, cnt) =>
    (cnt == wantCnt) && (outCode == wantOut) && (endQ? == wantEnd?) && (outBits == wantBits)

def pushTrim (b : Bool) (xs : List Bool) : List Bool :=
  match b, xs with
  | false, [] => []
  | _, _ => b :: xs

def moveZip (l : List Bool) (w : Bool) (r : List Bool) (d : Dir) :
    List Bool × Bool × List Bool :=
  match d with
  | Dir.L =>
    match l with
    | [] => ([], false, pushTrim w r)
    | b :: tl => (tl, b, pushTrim w r)
  | Dir.R =>
    match r with
    | [] => (pushTrim w l, false, [])
    | b :: tl => (pushTrim w l, b, tl)

def stepCfg (step : StepFn) (cfg : Config) : Option Config :=
  match step cfg.q cfg.cur with
  | some (w, d, some nq) =>
    let (l', c', r') := moveZip cfg.left w cfg.right d
    some ⟨nq, l', c', r'⟩
  | _ => none

def runNAvoid (step : StepFn) (avoid : SlotPred) : Nat → Config → Option Config
  | 0, cfg => some cfg
  | n + 1, cfg =>
    if avoid cfg.q cfg.cur then none
    else
      match stepCfg step cfg with
      | some cfg' => runNAvoid step avoid n cfg'
      | none => none

-- O(1)-per-step strict TNF verifier: visited set is always {0, ..., maxSeen}.
def runNCheckTNF (step : StepFn) (Q : Nat) : Nat → Config → Nat → Bool
  | 0, _, maxSeen => maxSeen + 1 == Q
  | n + 1, cfg, maxSeen =>
    if maxSeen + 1 == Q then true
    else
      match step cfg.q cfg.cur with
      | some (w, d, some nq) =>
        if nq <= maxSeen then
          let (l', c', r') := moveZip cfg.left w cfg.right d
          runNCheckTNF step Q n ⟨nq, l', c', r'⟩ maxSeen
        else if nq == maxSeen + 1 then
          let (l', c', r') := moveZip cfg.left w cfg.right d
          runNCheckTNF step Q n ⟨nq, l', c', r'⟩ (maxSeen + 1)
        else false
      | _ => false

def runNVisitAll (step : StepFn) (Q : Nat) : Nat → Config → List Nat → Bool
  | 0, _, seen => seen.length == Q
  | n + 1, cfg, seen =>
    if seen.length == Q then true
    else
      match step cfg.q cfg.cur with
      | some (w, d, some nq) =>
        let seen' := if seen.contains nq then seen else seen ++ [nq]
        let (l', c', r') := moveZip cfg.left w cfg.right d
        runNVisitAll step Q n ⟨nq, l', c', r'⟩ seen'
      | _ => false

theorem runNAvoid_add (step : StepFn) (avoid : SlotPred) (a b : Nat) (cfg : Config) :
    runNAvoid step avoid (a + b) cfg = (runNAvoid step avoid a cfg).bind (runNAvoid step avoid b) := by
  induction a generalizing cfg with
  | zero => simp [runNAvoid, Option.bind]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [runNAvoid]
    by_cases h : avoid cfg.q cfg.cur = true
    · simp [h, Option.bind]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases hst : stepCfg step cfg with
      | none => rfl
      | some cfg' => simpa [Option.bind] using ih cfg'

theorem runNAvoid_split (step : StepFn) (avoid : SlotPred) (n a b : Nat) (cfg : Config)
    (h : n = a + b) :
    runNAvoid step avoid n cfg = (runNAvoid step avoid a cfg).bind (runNAvoid step avoid b) := by
  rw [h, runNAvoid_add]

theorem opt_bind_runNAvoid (step : StepFn) (avoid : SlotPred) (n a b : Nat) (h : n = a + b) (oc : Option Config) :
    oc.bind (runNAvoid step avoid n) = (oc.bind (runNAvoid step avoid a)).bind (runNAvoid step avoid b) := by
  cases oc with
  | none => rfl
  | some c => exact runNAvoid_split step avoid n a b c h

theorem opt_bind2_runNAvoid (step : StepFn) (avoid : SlotPred) (n a b : Nat) (h : n = a + b) (oc : Option Config) :
    oc.bind (fun c => (stepCfg step c).bind (runNAvoid step avoid n)) =
    (oc.bind (fun c => (stepCfg step c).bind (runNAvoid step avoid a))).bind (runNAvoid step avoid b) := by
  cases oc with
  | none => rfl
  | some c => exact opt_bind_runNAvoid step avoid n a b h (stepCfg step c)

theorem cons_of_ne_nil {α : Type} (xs : List α) (h : xs ≠ []) : ∃ a rest, xs = a :: rest := by
  cases xs with
  | nil => contradiction
  | cons a rest => exact ⟨a, rest, rfl⟩

def repB (x : Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => x :: repB x n

def rep2B (a b : Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => a :: b :: rep2B a b n

def rep4B (a b c d : Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => a :: b :: c :: d :: rep4B a b c d n

def step : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.R, some 19)
  | 1, false => some (true, Dir.L, some 2)
  | 1, true => some (true, Dir.R, some 11)
  | 2, false => some (false, Dir.L, some 13)
  | 2, true => some (true, Dir.L, some 3)
  | 3, false => some (false, Dir.L, some 4)
  | 3, true => some (true, Dir.L, some 6)
  | 4, false => some (true, Dir.R, some 5)
  | 4, true => some (false, Dir.L, some 13)
  | 5, false => some (true, Dir.R, some 6)
  | 5, true => some (true, Dir.L, some 7)
  | 6, false => some (false, Dir.L, some 16)
  | 6, true => some (false, Dir.L, some 7)
  | 7, false => some (true, Dir.L, some 8)
  | 7, true => some (false, Dir.L, some 5)
  | 8, false => some (false, Dir.R, some 9)
  | 8, true => some (true, Dir.L, some 7)
  | 9, false => some (false, Dir.R, some 11)
  | 9, true => some (true, Dir.R, some 10)
  | 10, false => some (false, Dir.R, some 19)
  | 10, true => some (false, Dir.R, some 9)
  | 11, false => some (false, Dir.R, some 12)
  | 11, true => some (false, Dir.R, some 1)
  | 12, false => some (false, Dir.L, some 16)
  | 12, true => some (true, Dir.L, some 2)
  | 13, false => some (true, Dir.L, some 14)
  | 13, true => some (false, Dir.L, some 18)
  | 14, false => some (true, Dir.L, some 15)
  | 14, true => some (true, Dir.L, some 13)
  | 15, false => some (false, Dir.R, some 0)
  | 15, true => some (false, Dir.L, some 5)
  | 16, false => some (false, Dir.L, some 3)
  | 16, true => some (true, Dir.R, some 17)
  | 17, false => some (true, Dir.R, some 16)
  | 17, true => some (false, Dir.R, some 16)
  | 18, false => some (true, Dir.R, some 15)
  | 18, true => some (true, Dir.L, some 13)
  | 19, false => some (true, Dir.R, some 0)
  | 19, true => some (false, Dir.R, some 0)
  | _, _ => none

def isBeep : SlotPred := fun q b => q == 4 && b == false

theorem total_ok : checkTotal step 20 = true := rfl
theorem halts_ok : countHalts step 20 = 0 := rfl
theorem canonical_1RB : step 0 false = some (true, Dir.R, some 1) := rfl
theorem strict_tnf_all_visited : runNCheckTNF step 20 100 ⟨0, [], false, []⟩ 0 = true := rfl

-- ALL 26 core fused windows avoid beep transition (4, false) completely!
def wins_chunk_0 : List WinSpec := [
  (7, 1, [false, false], 2, some 10, [false, true], 7),
  (7, 1, [true, false], 1, some 7, [true, true], 2),
  (7, 1, [false, true], 2, some 16, [true, true], 7),
  (7, 1, [true, true], 1, some 7, [true, false], 2),
  (13, 1, [false, false], 1, some 15, [true, true], 2),
  (13, 1, [true, false], 1, some 13, [true, true], 2),
  (13, 1, [false, true], 2, some 0, [true, false], 7),
  (13, 1, [true, true], 1, some 13, [true, false], 2),
  (3, 1, [true, false], 1, some 13, [false, false], 2),
  (3, 1, [true, true], 1, some 7, [false, true], 2),
  (15, 1, [false, false], 2, some 0, [false, false], 7),
  (15, 1, [false, true], 2, some 16, [true, true], 7),
  (16, 0, [true, false], 2, some 16, [true, true], 2),
  (16, 0, [false, true], 1, some 3, [false, true], 7),
  (16, 0, [true, true], 2, some 16, [true, false], 2),
  (10, 0, [true, false], 2, some 11, [false, false], 2),
  (10, 0, [false, true], 2, some 0, [false, false], 2),
  (10, 0, [true, true], 2, some 10, [false, true], 2),
  (0, 0, [false, false], 1, some 3, [true, true], 7),
  (0, 0, [true, false], 2, some 0, [true, true], 2),
  (0, 0, [false, true], 2, some 11, [true, true], 2),
  (0, 0, [true, true], 2, some 0, [true, false], 2),
  (11, 0, [false, false], 1, some 3, [false, false], 7),
  (11, 0, [true, false], 1, some 13, [false, true], 7),
  (11, 0, [false, true], 1, some 13, [false, true], 7),
  (11, 0, [true, true], 2, some 11, [false, true], 2)
]
theorem wins_chunk_0_ok : wins_chunk_0.all (checkWinAvoid step isBeep) = true := rfl

-- Beep window #26 triggers beep transition (4, false) EXACTLY ONCE!
def beep_window : WinSpec :=
  (3, 1, [false, false, true, true], 1, some 7, [true, false, false, true], 12)
theorem beep_window_fires_once : checkWinMarkCount step isBeep 1 beep_window = true := rfl

-- Literal blank-tape (0^inf) execution:
theorem blank_to_beep1 : runNAvoid step isBeep 4 ⟨0, [], false, []⟩ = some ⟨4, [], false, [false, true, true]⟩ := rfl
theorem beep1_fires_at_5 :
    stepCfg step ⟨4, [], false, [false, true, true]⟩ = some ⟨5, [true], false, [true, true]⟩ ∧
    isBeep 4 false = true := ⟨rfl, rfl⟩
theorem beep1_to_beep2 : runNAvoid step isBeep 69 ⟨5, [true], false, [true, true]⟩ = some ⟨4, [true, false, true, false, true, false, true], false, [false, true, true]⟩ := rfl
theorem beep2_fires_at_75 :
    stepCfg step ⟨4, [true, false, true, false, true, false, true], false, [false, true, true]⟩ = some ⟨5, [true, true, false, true, false, true, false, true], false, [true, true]⟩ ∧
    isBeep 4 false = true := ⟨rfl, rfl⟩
theorem beep2_to_depth5_dyck_c0 : runNAvoid step isBeep 700 ⟨5, [true, true, false, true, false, true, false, true], false, [true, true]⟩ = some ⟨7, [], false, [true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, false, true, false, true, false, true, false, true]⟩ := rfl
theorem beep2_to_depth5_dyck_c1 : runNAvoid step isBeep 683 ⟨7, [], false, [true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, false, true, false, true, false, true, false, true]⟩ = some ⟨11, [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, false, true, false, true], false, []⟩ := rfl
theorem beep2_to_depth5_dyck : runNAvoid step isBeep 1383 ⟨5, [true, true, false, true, false, true, false, true], false, [true, true]⟩ = some ⟨11, [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, false, true, false, true], false, []⟩ := by
  rw [runNAvoid_split step isBeep 1383 700 683 _ (by omega), beep2_to_depth5_dyck_c0]
  simp only [Option.bind]
  exact beep2_to_depth5_dyck_c1


-- ==================== State-Beep Companion (bin_pa21_state, 21 states) ====================
def stepState : StepFn
  | 0, false => some (true, Dir.R, some 1)
  | 0, true => some (true, Dir.R, some 19)
  | 1, false => some (true, Dir.L, some 2)
  | 1, true => some (true, Dir.R, some 11)
  | 2, false => some (false, Dir.L, some 13)
  | 2, true => some (true, Dir.L, some 3)
  | 3, false => some (false, Dir.L, some 4)
  | 3, true => some (true, Dir.L, some 6)
  | 4, false => some (true, Dir.R, some 20)
  | 4, true => some (false, Dir.L, some 13)
  | 5, false => some (true, Dir.R, some 6)
  | 5, true => some (true, Dir.L, some 7)
  | 6, false => some (false, Dir.L, some 16)
  | 6, true => some (false, Dir.L, some 7)
  | 7, false => some (true, Dir.L, some 8)
  | 7, true => some (false, Dir.L, some 5)
  | 8, false => some (false, Dir.R, some 9)
  | 8, true => some (true, Dir.L, some 7)
  | 9, false => some (false, Dir.R, some 11)
  | 9, true => some (true, Dir.R, some 10)
  | 10, false => some (false, Dir.R, some 19)
  | 10, true => some (false, Dir.R, some 9)
  | 11, false => some (false, Dir.R, some 12)
  | 11, true => some (false, Dir.R, some 1)
  | 12, false => some (false, Dir.L, some 16)
  | 12, true => some (true, Dir.L, some 2)
  | 13, false => some (true, Dir.L, some 14)
  | 13, true => some (false, Dir.L, some 18)
  | 14, false => some (true, Dir.L, some 15)
  | 14, true => some (true, Dir.L, some 13)
  | 15, false => some (false, Dir.R, some 0)
  | 15, true => some (false, Dir.L, some 5)
  | 16, false => some (false, Dir.L, some 3)
  | 16, true => some (true, Dir.R, some 17)
  | 17, false => some (true, Dir.R, some 16)
  | 17, true => some (false, Dir.R, some 16)
  | 18, false => some (true, Dir.R, some 15)
  | 18, true => some (true, Dir.L, some 13)
  | 19, false => some (true, Dir.R, some 0)
  | 19, true => some (false, Dir.R, some 0)
  | 20, false => some (true, Dir.R, some 6)
  | 20, true => some (true, Dir.L, some 7)
  | _, _ => none

theorem state_total_ok : checkTotal stepState 21 = true := rfl
theorem state_halts_ok : countHalts stepState 21 = 0 := rfl
theorem state_canonical_1RB : stepState 0 false = some (true, Dir.R, some 1) := rfl
theorem state_all_visited : runNVisitAll stepState 21 2000 ⟨0, [], false, []⟩ [0] = true := rfl

def projQ (q : Nat) : Nat := if q == 20 then 5 else q

def checkStepLockstep : Nat → Bool
  | 0 => true
  | q + 1 =>
    let okB (b : Bool) : Bool :=
      match step (projQ q) b, stepState q b with
      | some (w1, d1, some nq1), some (w2, d2, some nq2) =>
        (w1 == w2) && (d1 == d2) && (projQ nq2 == nq1) && (nq2 < 21) &&
        ((nq2 == 20) == (projQ q == 4 && b == false))
      | _, _ => false
    okB false && okB true && checkStepLockstep q

theorem lockstep_table_ok : checkStepLockstep 21 = true := rfl

def runN (s : StepFn) : Nat → Config → Option Config
  | 0, cfg => some cfg
  | n + 1, cfg => (stepCfg s cfg).bind (runN s n)

def projCfg (cfg : Config) : Config := ⟨projQ cfg.q, cfg.left, cfg.cur, cfg.right⟩

theorem lockstep_one_step (q : Nat) (hq : q < 21) (b : Bool) :
    ∃ w d nq1 nq2,
      step (projQ q) b = some (w, d, some nq1) ∧
      stepState q b = some (w, d, some nq2) ∧
      projQ nq2 = nq1 ∧
      nq2 < 21 ∧
      (nq2 = 20 ↔ projQ q = 4 ∧ b = false) := by
  have hbound : ∀ m, checkStepLockstep m = true → ∀ q' < m,
      ∃ w d nq1 nq2,
        step (projQ q') b = some (w, d, some nq1) ∧
        stepState q' b = some (w, d, some nq2) ∧
        projQ nq2 = nq1 ∧
        nq2 < 21 ∧
        (nq2 = 20 ↔ projQ q' = 4 ∧ b = false) := by
    intro m hm
    induction m with
    | zero => intro q' hlt; omega
    | succ k ih =>
      simp only [checkStepLockstep, Bool.and_eq_true] at hm
      rcases hm with ⟨⟨h0, h1⟩, hrest⟩
      intro q' hlt
      by_cases heq : q' = k
      · subst heq
        have hb : (match step (projQ q') b, stepState q' b with
            | some (w1, d1, some nq1), some (w2, d2, some nq2) =>
              (w1 == w2) && (d1 == d2) && (projQ nq2 == nq1) && (nq2 < 21) &&
              ((nq2 == 20) == (projQ q' == 4 && b == false))
            | _, _ => false) = true := by
          cases b with
          | false => exact h0
          | true => exact h1
        cases hs1 : step (projQ q') b with
        | none => rw [hs1] at hb; cases hb
        | some tr1 =>
          rcases tr1 with ⟨w1, d1, nq1?⟩
          cases nq1? with
          | none => rw [hs1] at hb; cases hb
          | some nq1 =>
            cases hs2 : stepState q' b with
            | none => rw [hs1, hs2] at hb; cases hb
            | some tr2 =>
              rcases tr2 with ⟨w2, d2, nq2?⟩
              cases nq2? with
              | none => rw [hs1, hs2] at hb; cases hb
              | some nq2 =>
                rw [hs1, hs2] at hb
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
                rcases hb with ⟨⟨⟨⟨hw, hd⟩, hp⟩, hlt2⟩, hiff⟩
                subst hw; subst hd
                refine ⟨w1, d1, nq1, nq2, rfl, rfl, hp, hlt2, ?_⟩
                constructor
                · intro h2; rw [h2] at hiff
                  have hs := hiff.symm
                  simp only [beq_self_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
                  exact hs
                · intro ⟨hq1, hb1⟩; rw [hq1, hb1] at hiff
                  simp only [beq_self_eq_true, Bool.and_self, beq_iff_eq] at hiff
                  exact hiff
      · exact ih hrest q' (by omega)
  exact hbound 21 lockstep_table_ok q hq

theorem state_beep_equiv_all_n (n : Nat) (cfg : Config) (hq : cfg.q < 21) :
    ∃ cfg', runN stepState n cfg = some cfg' ∧
            runN step n (projCfg cfg) = some (projCfg cfg') ∧
            cfg'.q < 21 := by
  induction n generalizing cfg with
  | zero => exact ⟨cfg, rfl, rfl, hq⟩
  | succ k ih =>
    rcases lockstep_one_step cfg.q hq cfg.cur with ⟨w, d, nq1, nq2, h1, h2, hp, hlt2, _⟩
    let mv := moveZip cfg.left w cfg.right d
    let nxt : Config := ⟨nq2, mv.1, mv.2.1, mv.2.2⟩
    have hstepS : stepCfg stepState cfg = some nxt := by
      simp [stepCfg, h2, nxt, mv]
    have hstepB : stepCfg step (projCfg cfg) = some (projCfg nxt) := by
      simp [stepCfg, projCfg, h1, hp, nxt, mv]
    rcases ih nxt hlt2 with ⟨cfg', hrS, hrB, hq'⟩
    refine ⟨cfg', ?_, ?_, hq'⟩
    · simp [runN, hstepS, Option.bind, hrS]
    · simp [runN, hstepB, Option.bind, hrB]


end BeeperPA20

#print axioms BeeperPA20.total_ok
#print axioms BeeperPA20.halts_ok
#print axioms BeeperPA20.canonical_1RB
#print axioms BeeperPA20.strict_tnf_all_visited
#print axioms BeeperPA20.wins_chunk_0_ok
#print axioms BeeperPA20.beep_window_fires_once
#print axioms BeeperPA20.blank_to_beep1
#print axioms BeeperPA20.beep1_fires_at_5
#print axioms BeeperPA20.beep1_to_beep2
#print axioms BeeperPA20.beep2_fires_at_75
#print axioms BeeperPA20.beep2_to_depth5_dyck
#print axioms BeeperPA20.state_total_ok
#print axioms BeeperPA20.state_halts_ok
#print axioms BeeperPA20.state_all_visited
#print axioms BeeperPA20.lockstep_one_step
#print axioms BeeperPA20.state_beep_equiv_all_n
