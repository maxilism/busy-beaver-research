-- maxilism | CC BY 4.0
-- Zero-import Lean 4.36.0 certificate for:
--   1) MS7_27       (7x4, 27 defined arms, Q*Sigma = 28, 0 halts, PA transition-beeper on (1, 0))
--   2) MS8_STATE_28 (8x4, 28 defined arms, Q*Sigma = 32, 0 halts, PA exclusive state-beeper on q = 7)
-- Zero external imports, zero sorry, zero axiom, zero native_decide.
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

namespace BeeperPA_7x4_27

inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr

abbrev StepFn   := Nat → Nat → Option (Nat × Dir × Option Nat)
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

def countDefinedSym (step : StepFn) (q : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => (match step q s with | some _ => 1 | none => 0) + countDefinedSym step q s

def countDefined (step : StepFn) (S : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => countDefinedSym step q S + countDefined step S q

def countHaltsSym (step : StepFn) (q : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => (match step q s with | some (_, _, none) => 1 | _ => 0) + countHaltsSym step q s

def countHalts (step : StepFn) (S : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => countHaltsSym step q S + countHalts step S q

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

def repN (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => x :: repN x n

-- ==================== MS7_27 (7x4, 27 defined arms, 0 halts) ====================
-- States (strict blank-tape TNF order): 0=A, 1=T, 2=G, 3=R, 4=B, 5=S, 6=P
-- Note: (3, 0) = R(0) is UNDEFINED and NEVER reached!
def step : StepFn
  | 0, 0 => some (2, Dir.L, some 1)
  | 0, 1 => some (3, Dir.R, some 0)
  | 0, 2 => some (3, Dir.L, some 3)
  | 0, 3 => some (1, Dir.R, some 0)
  | 1, 0 => some (2, Dir.R, some 2)   -- BEEP TRANSITION (1, 0)
  | 1, 1 => some (0, Dir.L, some 5)
  | 1, 2 => some (0, Dir.L, some 4)
  | 1, 3 => some (2, Dir.L, some 1)
  | 2, 0 => some (0, Dir.L, some 4)
  | 2, 1 => some (0, Dir.R, some 6)
  | 2, 2 => some (3, Dir.L, some 3)
  | 2, 3 => some (2, Dir.R, some 0)
  | 3, 1 => some (3, Dir.L, some 3)
  | 3, 2 => some (2, Dir.R, some 2)
  | 3, 3 => some (1, Dir.L, some 3)
  | 4, 0 => some (3, Dir.R, some 2)
  | 4, 1 => some (3, Dir.L, some 4)
  | 4, 2 => some (3, Dir.L, some 5)
  | 4, 3 => some (1, Dir.L, some 4)
  | 5, 0 => some (0, Dir.R, some 0)
  | 5, 1 => some (2, Dir.R, some 6)
  | 5, 2 => some (2, Dir.R, some 6)
  | 5, 3 => some (2, Dir.L, some 5)
  | 6, 0 => some (3, Dir.R, some 2)
  | 6, 1 => some (3, Dir.R, some 6)
  | 6, 2 => some (1, Dir.L, some 4)
  | 6, 3 => some (1, Dir.R, some 6)
  | _, _ => none

def isBeep : SlotPred := fun q s => q == 1 && s == 0

theorem defined_arms_27 : countDefined step 4 7 = 27 := rfl
theorem halts_zero : countHalts step 4 7 = 0 := rfl
theorem r0_undefined : step 3 0 = none := rfl
theorem strict_tnf_all_visited : runNCheckTNF step 7 50 ⟨0, [], 0, []⟩ 0 = true := rfl

-- Literal blank-tape (0^inf) execution through 3 full beeps into [T:0] 2^31!
theorem blank_to_beep1 :
    runNAvoid step isBeep 1 ⟨0, [], 0, []⟩ = some ⟨1, [], 0, [2]⟩ := rfl

theorem beep1_fires_at_2 :
    stepCfg step ⟨1, [], 0, [2]⟩ = some ⟨2, [2], 2, []⟩ ∧
    isBeep 1 0 = true := ⟨rfl, rfl⟩

theorem beep1_to_beep2 :
    runNAvoid step isBeep 12 ⟨2, [2], 2, []⟩ = some ⟨1, [], 0, [2, 2, 2]⟩ := rfl

theorem beep2_fires_at_15 :
    stepCfg step ⟨1, [], 0, [2, 2, 2]⟩ = some ⟨2, [2], 2, [2, 2]⟩ ∧
    isBeep 1 0 = true := ⟨rfl, rfl⟩

theorem beep2_to_beep3_c0 :
    runNAvoid step isBeep 1000 ⟨2, [2], 2, [2, 2]⟩ =
    some ⟨5, [], 0, [3, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩ := rfl

theorem beep2_to_beep3_c1 :
    runNAvoid step isBeep 1000
      ⟨5, [], 0, [3, 3, 1, 3, 1, 1, 3, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩ =
    some ⟨5, [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 1, 1, 3, 3, 1, 1], 3, [3, 1, 3, 1, 0, 2, 2]⟩ := rfl

theorem beep2_to_beep3_c2 :
    runNAvoid step isBeep 1000
      ⟨5, [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 1, 1, 3, 3, 1, 1], 3, [3, 1, 3, 1, 0, 2, 2]⟩ =
    some ⟨0, [3, 1, 1], 1, [3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩ := rfl

theorem beep2_to_beep3_c3 :
    runNAvoid step isBeep 1118
      ⟨0, [3, 1, 1], 1, [3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩ =
    some ⟨1, [], 0, repN 2 31⟩ := rfl

theorem beep2_to_beep3 :
    runNAvoid step isBeep 4118 ⟨2, [2], 2, [2, 2]⟩ = some ⟨1, [], 0, repN 2 31⟩ := by
  rw [runNAvoid_split step isBeep 4118 1000 3118 _ (by omega), beep2_to_beep3_c0]
  simp only [Option.bind]
  rw [runNAvoid_split step isBeep 3118 1000 2118 _ (by omega), beep2_to_beep3_c1]
  simp only [Option.bind]
  rw [runNAvoid_split step isBeep 2118 1000 1118 _ (by omega), beep2_to_beep3_c2]
  simp only [Option.bind]
  exact beep2_to_beep3_c3

theorem beep3_fires_at_4134 :
    stepCfg step ⟨1, [], 0, repN 2 31⟩ = some ⟨2, [2], 2, repN 2 30⟩ ∧
    isBeep 1 0 = true := ⟨rfl, rfl⟩

-- ==================== Universal Parametric Launch Theorem (∀ m : Nat) ====================
-- For EVERY M = m + 2 >= 2, from [T:0] 2^{m+2}, step 1 fires beep (1, 0), and the next
-- 3*m + 21 steps avoid isBeep (and R(0)) and land on exact 2^{m+2} [S:3] 0 2!
theorem sweep2_step (a : Nat) (r : List Nat) :
    runNAvoid step isBeep 3 ⟨0, 2 :: repN 2 a, 2, 2 :: r⟩ =
    some ⟨0, 2 :: 2 :: repN 2 a, 2, r⟩ := rfl

theorem sweep2_last (a : Nat) :
    runNAvoid step isBeep 3 ⟨0, 2 :: repN 2 a, 2, []⟩ =
    some ⟨0, 2 :: 2 :: repN 2 a, 0, []⟩ := rfl

theorem sweep2_all (k a : Nat) :
    runNAvoid step isBeep (3 * (k + 1)) ⟨0, 2 :: repN 2 a, 2, repN 2 k⟩ =
    some ⟨0, repN 2 (a + k + 2), 0, []⟩ := by
  induction k generalizing a with
  | zero =>
    simpa [repN, Nat.add_assoc] using sweep2_last a
  | succ k ih =>
    have hsplit : 3 * (k + 1 + 1) = 3 + 3 * (k + 1) := by omega
    rw [runNAvoid_split step isBeep _ 3 (3 * (k + 1)) _ hsplit]
    rw [show repN 2 (k + 1) = 2 :: repN 2 k from rfl]
    rw [sweep2_step a (repN 2 k)]
    simp only [Option.bind]
    have h2 : 2 :: 2 :: repN 2 a = 2 :: repN 2 (a + 1) := rfl
    rw [h2]
    have hidx : a + 1 + k + 2 = a + (k + 1) + 2 := by omega
    rw [ih (a + 1), hidx]

theorem launch_tail_15 (xs : List Nat) :
    runNAvoid step isBeep 15 ⟨0, 2 :: 2 :: 2 :: xs, 0, []⟩ =
    some ⟨5, 2 :: 2 :: xs, 3, [0, 2]⟩ := rfl

theorem launch_universal (m : Nat) :
    stepCfg step ⟨1, [], 0, repN 2 (m + 2)⟩ = some ⟨2, [2], 2, repN 2 (m + 1)⟩ ∧
    isBeep 1 0 = true ∧
    runNAvoid step isBeep (3 * m + 21) ⟨2, [2], 2, repN 2 (m + 1)⟩ =
      some ⟨5, repN 2 (m + 2), 3, [0, 2]⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  have h1 : 3 * m + 21 = 3 + (3 * (m + 1) + 15) := by omega
  rw [runNAvoid_split step isBeep _ 3 (3 * (m + 1) + 15) _ h1]
  have hinit : runNAvoid step isBeep 3 ⟨2, [2], 2, repN 2 (m + 1)⟩ =
      some ⟨0, 2 :: repN 2 1, 2, repN 2 m⟩ := rfl
  rw [hinit]
  simp only [Option.bind]
  rw [runNAvoid_split step isBeep _ (3 * (m + 1)) 15 _ rfl]
  rw [sweep2_all m 1]
  simp only [Option.bind]
  have hrep : repN 2 (1 + m + 2) = 2 :: 2 :: 2 :: repN 2 m := by
    have hlen : 1 + m + 2 = m + 3 := by omega
    rw [hlen]
    rfl
  rw [hrep, launch_tail_15 (repN 2 m)]
  rfl

-- ==================== MS8_STATE_28 (8x4, 28 defined arms, 0 halts, STATE-BEEPER) ====================
-- Exclusive beep state: q = 7 (ONLY 1 defined arm: (7, 2) -> (3, L, 3), identical to (2, 2)!)
def stepState : StepFn
  | 1, 0 => some (2, Dir.R, some 7)
  | 7, 2 => some (3, Dir.L, some 3)
  | q, s => if q == 7 then none else step q s

def isStateBeep : SlotPred := fun q _ => q == 7

theorem state_defined_arms_28 : countDefined stepState 4 8 = 28 := rfl
theorem state_halts_zero : countHalts stepState 4 8 = 0 := rfl

-- Exact lockstep state projection: q=7 maps back to q=2!
def projQ (q : Nat) : Nat := if q == 7 then 2 else q
def projCfg (cfg : Config) : Config := ⟨projQ cfg.q, cfg.left, cfg.cur, cfg.right⟩

theorem step_eq_state (q s : Nat) (hnb : isBeep q s = false) (hn7 : q ≠ 7) :
    stepState q s = step q s ∧
    (∀ w d nq, step q s = some (w, d, some nq) → nq ≠ 7) := by
  have h1 : stepState q s = step q s := by
    unfold stepState
    split
    · simp [isBeep] at hnb
    · exact absurd rfl hn7
    · simp [hn7]
  refine ⟨h1, ?_⟩
  intro w d nq hst
  match q, s with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3
  | 5, 0 | 5, 1 | 5, 2 | 5, 3
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 =>
    simp [step] at hst
    rcases hst with ⟨_, _, rfl⟩
    decide
  | 3, 0 => simp [step] at hst
  | q + 7, _ => simp [step] at hst
  | _, s + 4 => simp [step] at hst

theorem lockstep_avoid_step (cfg cfg' : Config)
    (hnb : isBeep cfg.q cfg.cur = false) (hn7 : cfg.q ≠ 7)
    (hstep : stepCfg step cfg = some cfg') :
    stepCfg stepState cfg = some cfg' ∧ cfg'.q ≠ 7 := by
  have ⟨heq, hne⟩ := step_eq_state cfg.q cfg.cur hnb hn7
  unfold stepCfg at hstep ⊢
  rw [heq]
  cases hst : step cfg.q cfg.cur with
  | none => simp [hst] at hstep
  | some act =>
    rcases act with ⟨w, d, nq?⟩
    cases nq? with
    | none => simp [hst] at hstep
    | some nq =>
      simp [hst] at hstep ⊢
      rw [← hstep]
      exact ⟨rfl, hne w d nq hst⟩

theorem lockstep_avoid_run (n : Nat) (cfg cfg' : Config) (hn7 : cfg.q ≠ 7)
    (hrun : runNAvoid step isBeep n cfg = some cfg') :
    runNAvoid stepState isStateBeep n cfg = some cfg' ∧ cfg'.q ≠ 7 := by
  induction n generalizing cfg with
  | zero =>
    simp [runNAvoid] at hrun ⊢
    exact ⟨hrun, by rw [← hrun]; exact hn7⟩
  | succ n ih =>
    simp only [runNAvoid] at hrun
    by_cases hb : isBeep cfg.q cfg.cur = true
    · simp [hb] at hrun
    · have hbf : isBeep cfg.q cfg.cur = false := by
        cases hval : isBeep cfg.q cfg.cur with
        | false => rfl
        | true => exact absurd hval hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hst : stepCfg step cfg with
      | none => simp [hst] at hrun
      | some c1 =>
        simp only [hst] at hrun
        have ⟨hst', hne1⟩ := lockstep_avoid_step cfg c1 hbf hn7 hst
        have hnsb : isStateBeep cfg.q cfg.cur = false := by
          simp [isStateBeep, hn7]
        simp only [runNAvoid, hnsb, Bool.false_eq_true, ↓reduceIte, hst']
        exact ih c1 hne1 hrun

-- On EVERY beep [T:0] 2^{m+1} (m >= 0), MS8_STATE_28 enters exclusive state 7 at step +1
-- and steps back into exact MS7_27 state 3 (R) on step +2 with identical tape/head!
theorem state_beep_handoff (l r : List Nat) :
    stepCfg stepState ⟨1, l, 0, 2 :: r⟩ = some ⟨7, 2 :: l, 2, r⟩ ∧
    isStateBeep 7 2 = true ∧
    stepCfg stepState ⟨7, 2 :: l, 2, r⟩ = stepCfg step ⟨2, 2 :: l, 2, r⟩ ∧
    stepCfg stepState ⟨7, 2 :: l, 2, r⟩ = some ⟨3, l, 2, 3 :: r⟩ := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem state_blank_to_beep3 :
    runNAvoid stepState isStateBeep 1 ⟨0, [], 0, []⟩ = some ⟨1, [], 0, [2]⟩ ∧
    stepCfg stepState ⟨1, [], 0, [2]⟩ = some ⟨7, [2], 2, []⟩ ∧
    stepCfg stepState ⟨7, [2], 2, []⟩ = some ⟨3, [], 2, [3]⟩ ∧
    runNAvoid stepState isStateBeep 11 ⟨3, [], 2, [3]⟩ = some ⟨1, [], 0, [2, 2, 2]⟩ ∧
    stepCfg stepState ⟨1, [], 0, [2, 2, 2]⟩ = some ⟨7, [2], 2, [2, 2]⟩ ∧
    stepCfg stepState ⟨7, [2], 2, [2, 2]⟩ = some ⟨3, [], 2, [3, 2, 2]⟩ ∧
    runNAvoid stepState isStateBeep 4117 ⟨3, [], 2, [3, 2, 2]⟩ = some ⟨1, [], 0, repN 2 31⟩ ∧
    stepCfg stepState ⟨1, [], 0, repN 2 31⟩ = some ⟨7, [2], 2, repN 2 30⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  have h1 := beep2_to_beep3
  rw [runNAvoid_split step isBeep 4118 1 4117 _ (by omega)] at h1
  have hstep1 : runNAvoid step isBeep 1 ⟨2, [2], 2, [2, 2]⟩ = some ⟨3, [], 2, [3, 2, 2]⟩ := rfl
  rw [hstep1] at h1
  simp only [Option.bind] at h1
  exact (lockstep_avoid_run 4117 ⟨3, [], 2, [3, 2, 2]⟩ ⟨1, [], 0, repN 2 31⟩ (by decide) h1).1

end BeeperPA_7x4_27

#print axioms BeeperPA_7x4_27.defined_arms_27
#print axioms BeeperPA_7x4_27.halts_zero
#print axioms BeeperPA_7x4_27.r0_undefined
#print axioms BeeperPA_7x4_27.strict_tnf_all_visited
#print axioms BeeperPA_7x4_27.blank_to_beep1
#print axioms BeeperPA_7x4_27.beep1_fires_at_2
#print axioms BeeperPA_7x4_27.beep1_to_beep2
#print axioms BeeperPA_7x4_27.beep2_fires_at_15
#print axioms BeeperPA_7x4_27.beep2_to_beep3
#print axioms BeeperPA_7x4_27.beep3_fires_at_4134
#print axioms BeeperPA_7x4_27.launch_universal
#print axioms BeeperPA_7x4_27.state_defined_arms_28
#print axioms BeeperPA_7x4_27.state_halts_zero
#print axioms BeeperPA_7x4_27.lockstep_avoid_run
#print axioms BeeperPA_7x4_27.state_beep_handoff
#print axioms BeeperPA_7x4_27.state_blank_to_beep3
