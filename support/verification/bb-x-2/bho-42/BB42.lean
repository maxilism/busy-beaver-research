/-!
# BB42 — Self-Contained Lean 4.36.0 Verification of `BB42_BHO_TNF` (`BB(42)`)

© 2026 maxilism. Licensed under the Creative Commons Attribution 4.0 International
License (CC BY 4.0). 100% original construction and formalization; zero external
imports, zero third-party code or transition tables.

This single self-contained file formalizes and kernel-checks the raw 42-state binary
Turing machine layer of **`BB42_BHO_TNF`** (canonical `1RB`-TNF):
`1RB1RA_0LC1LB_1RD1LD_1LA1LE_0LF0LC_1RG1LI_0RH0LF_0RL1RG_1LJ0La_1RL1LK_0LJ1Lq_1LM1RH_0LI1RN_1La1RO_1RN0RP_0RQ0RQ_1RU0RR_0RS0RS_0RT1RV_0Lq1LQ_1LZ1RS_1LS0RW_0Lj0RX_1LY1LY_1LE0Ll_0Lo0Rb_1Lc1RH_0Ld0Rh_0Le1Lc_0Lf1Ld_0Lg0RO_0Rh1Ri_0Rg1Rg_0Rg0RS_1Lk0RM_1Rb1LX_0Lm1Ln_1Lj1Ll_0Ll0Rh_0Lp1La_1RN1Lo_0LK0RG`

Architecture (95 public theorems across three namespaces, 100% `#print axioms`-audited):
1. `MacroReturn` (33 theorems): framed deterministic TM paths (`Path`, `framed`, `join`,
   `pushR`/`pushL`, `slideR`/`slideL`, `wordSlideR`/`wordSlideL`), symbol counting
   (`countSym`, `countOnes`), `haltLift`, state- and slot-invariant execution
   (`PathAvoiding`, `PathAvoidingSlot`, `CoreClosedExceptSlot`), and a sound O(1)
   zipper + binary-exponentiation evaluator (`runZPowers_sound`, `runZPowers_sound_slot`).
2. `BPSSMacro` (31 theorems): the 15-state 4-symbol destructive-`#` Buchholz /
   Pair-Sequence macro-TM `BPSS_H15_s1` (`bpss15Macro`: 50 active non-halting + 1 explicit
   halt `S1:. -> Z` = 51 active transitions, 9 unused slots), its exact `P1`-split
   representation (`bpss16Macro`), 1-to-1 step/path correspondence, mirrored 2-bit block
   encoding (`encSymMir`: `.` = `00`, `O` = `10`, `C` = `01`, `#` = `11`, proving
   `Sigma >= 2 * #_count`), generic bisimulation and framed halt lifting, and kernel-checked
   macro milestones (Turn 0 -> Turn 1 -> Turn 36 `fuel = 7` / canonical `fuel = 10`, plus
   pre-halting witnesses `1`, `omega`, `omega^omega`, and `eps_0`).
3. `BB42_Proofs` (31 theorems): direct proofs on canonical `1RB`-TNF `bb42` (`BB42_BHO_TNF`),
   including well-formedness (`42` states, `0` undefs, `A0 = 1RB`, unique halt `U0 = 1LZ`),
   strict `1RB`-TNF state visitation (`0..41` by step `944`), exact 38-state core embedding
   and algebraic core closure except reused dead slot `E1 = (4, 1)`, complete 51/51
   single-cell and 43/43 fused-window bisimulation avoiding boot `{0..3}` and `E1`,
   framed halt lifting (`Sigma >= 2 * (#_pre + 1)`), spotless infinite-blank-tape boot
   (`step 495 -> 496` permanent boot exit, `step 508` Turn 0 = `([[[[[[` = `psi_0(Omega_1^^5)`),
   and end-to-end lifted blank-tape milestones through Turn 1 and Turn 36 (`fuel = 10`).

Proof hygiene: ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms
(`#print axioms` strictly subset of `{propext, Classical.choice, Quot.sound}`),
compiled with `lean -DwarningAsError=true`.
-/

namespace MacroReturn

abbrev W := List Nat

structure Act where
  write : Nat
  right : Bool
  next : Option Nat  -- none = explicit writing halt, distinct from a missing action
  deriving DecidableEq, Repr

abbrev TM := List (List (Option Act))

structure C where
  q : Nat
  h : Int
  w : W
  deriving DecidableEq, Repr

def step (m : TM) (c : C) : Option C := do
  if c.h < 0 then none else
    let s ← c.w[c.h.toNat]?
    let row ← m[c.q]?
    let a ← (← row[s]?)
    let q ← a.next
    return ⟨q, c.h + (if a.right then 1 else -1), c.w.set c.h.toNat a.write⟩

def run (m : TM) : Nat → C → Option C
  | 0, c => some c
  | n + 1, c => (step m c).bind (run m n)

abbrev Path (m : TM) (k : Nat) (a b : C) := run m k a = some b

/-- For framed halts, represent a physically halted configuration by `q = m.length`.
    No such row exists: another move from it cannot succeed. Only explicit writing halt
    actions can enter this index (invalid destinations are dropped). -/
def haltLift (m : TM) : TM := m.map fun row => row.map fun slot => do
  let a ← slot
  match a.next with
  | none => some { a with next := some m.length }
  | some q => if q < m.length then some a else none

theorem join {m a b c k j} (x : Path m k a b) (y : Path m j b c) : Path m (k + j) a c := by
  induction k generalizing a with
  | zero => simp [Path, run] at x; subst b; simpa using y
  | succ k ih =>
    cases e : step m a with
    | none => simp [Path, run, e] at x
    | some v =>
      simpa [Path, Nat.succ_add, run, e] using
        (ih (a := v) (by simpa [Path, run, e] using x))

def frame (l r : W) (c : C) : C := ⟨c.q, (l.length : Int) + c.h, l ++ (c.w ++ r)⟩

private theorem frame1 {m c c'} (ok : step m c = some c') (l r : W) :
    step m (frame l r c) = some (frame l r c') := by
  by_cases neg : c.h < 0
  · simp [step, neg] at ok
  have nn : ¬ ((l.length : Int) + c.h < 0) := by omega
  have idx : ((l.length : Int) + c.h).toNat = l.length + c.h.toNat := by omega
  cases e : c.w[c.h.toNat]? with
  | none => simp [step, neg, e] at ok
  | some s =>
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    simp only [step, neg, ↓reduceIte, e] at ok
    cases er : m[c.q]? with
    | none => simp [er] at ok
    | some row =>
      cases ea : row[s]? with
      | none => simp [er, ea] at ok
      | some act =>
        cases act with
        | none => simp [er, ea] at ok
        | some a =>
          cases en : a.next with
          | none => simp [er, ea, en] at ok
          | some q =>
            simp [er, ea, en] at ok; subst c'
            simp [step, frame, nn, idx, List.getElem?_append_right (by omega : l.length ≤ l.length + c.h.toNat),
                  List.getElem?_append_left lt, e, er, ea, en,
                  List.set_append_right, List.set_append_left _ _ lt, Int.add_assoc]

theorem framed {m k c c'} (ok : Path m k c c') (l r : W) :
    Path m k (frame l r c) (frame l r c') := by
  induction k generalizing c with
  | zero => simp [Path, run] at ok ⊢; rw [ok]
  | succ k ih =>
    cases e : step m c with
    | none => simp [Path, run, e] at ok
    | some v =>
      simpa [Path, run, frame1 e] using
        (ih (c := v) (by simpa [Path, run, e] using ok))

def copies (a : W) : Nat → W
  | 0 => []
  | n + 1 => a ++ copies a n

private theorem snoc (a : W) (n : Nat) : copies a (n + 1) = copies a n ++ a := by
  induction n with
  | zero => simp [copies]
  | succ n ih => change a ++ copies a (n + 1) = (a ++ copies a n) ++ a; rw [ih, List.append_assoc]

theorem pushR {m q k} (h : Int) (a b carry : W)
    (one : Path m k ⟨q, h, carry ++ a⟩ ⟨q, (b.length : Int) + h, b ++ carry⟩) (n : Nat) :
    Path m (n * k) ⟨q, h, carry ++ copies a n⟩ ⟨q, ((copies b n).length : Int) + h, copies b n ++ carry⟩ := by
  induction n with
  | zero => simp [Path, run, copies]
  | succ n ih =>
    have x := framed one [] (copies a n)
    have y := framed ih b []
    simp [frame, List.append_assoc] at x y
    simpa [copies, Nat.succ_mul, Nat.add_comm (n * k) k, List.append_assoc, Int.add_assoc] using join x y

theorem pushL {m q k} (h : Int) (a b carry : W)
    (one : Path m k ⟨q, (a.length : Int) + h, a ++ carry⟩ ⟨q, h, carry ++ b⟩) (n : Nat) :
    Path m (n * k) ⟨q, ((copies a n).length : Int) + h, copies a n ++ carry⟩ ⟨q, h, carry ++ copies b n⟩ := by
  induction n with
  | zero => simp [Path, run, copies]
  | succ n ih =>
    have x := framed one (copies a n) []
    have y := framed ih [] b
    simp [frame, List.append_assoc] at x y
    simpa [snoc a n, snoc b n, Nat.succ_mul, Nat.add_comm (n * k) k, List.append_assoc, Int.add_assoc] using join x y

def left (q : Nat) (h : Int) (l a r : W) (n : Nat) : C :=
  ⟨q, h, l ++ (copies a n ++ r)⟩

def right (q : Nat) (h : Int) (l a r : W) (n : Nat) : C :=
  ⟨q, ((l.length : Int) + (copies a n).length) + h, l ++ (copies a n ++ r)⟩

theorem fixedL {m k q t h j l l'} (a r : W) (n : Nat)
    (p : Path m k ⟨q, h, l⟩ ⟨t, j, l'⟩) : Path m k (left q h l a r n) (left t j l' a r n) := by
  simpa [frame, left] using framed p [] (copies a n ++ r)

theorem fixedR {m k q t h j r r'} (l a : W) (n : Nat)
    (p : Path m k ⟨q, h, r⟩ ⟨t, j, r'⟩) : Path m k (right q h l a r n) (right t j l a r' n) := by
  simpa [frame, right, List.append_assoc] using framed p (l ++ copies a n) []

theorem slideR {m k q} (h : Int) (l a b carry r : W) (n : Nat)
    (one : Path m k ⟨q, h, carry ++ a⟩ ⟨q, (b.length : Int) + h, b ++ carry⟩) :
    Path m (n * k) (left q ((l.length : Int) + h) (l ++ carry) a r n) (right q h l b (carry ++ r) n) := by
  simpa [left, right, frame, List.append_assoc, Int.add_assoc] using framed (pushR h a b carry one n) l r

theorem slideL {m k q} (h : Int) (l a b carry r : W) (n : Nat)
    (one : Path m k ⟨q, (a.length : Int) + h, a ++ carry⟩ ⟨q, h, carry ++ b⟩) :
    Path m (n * k) (right q h l a (carry ++ r) n) (left q ((l.length : Int) + h) (l ++ carry) b r n) := by
  simpa [left, right, frame, List.append_assoc, Int.add_assoc] using framed (pushL h a b carry one n) l r

theorem wordSlideR {m q k} (h : Int) (carry pass : W) (f : Nat → Nat)
    (one : ∀ s ∈ pass, Path m k ⟨q, h, carry ++ [s]⟩ ⟨q, 1 + h, [f s] ++ carry⟩)
    (w : W) (ok : ∀ s ∈ w, s ∈ pass) :
    Path m (w.length * k) ⟨q, h, carry ++ w⟩ ⟨q, (w.length : Int) + h, w.map f ++ carry⟩ := by
  induction w with
  | nil => simp [Path, run]
  | cons s w ih =>
    have a := framed (one s (ok s (by simp))) [] w
    have b := framed (ih (fun x hx => ok x (by simp [hx]))) [f s] []
    simp [frame] at a b
    simpa [Nat.add_mul, Nat.add_comm (w.length * k) k, Int.add_assoc, Int.add_comm, Int.add_left_comm] using join a b

theorem wordSlideL {m q k} (h : Int) (carry pass : W) (f : Nat → Nat)
    (one : ∀ s ∈ pass, Path m k ⟨q, 1 + h, [s] ++ carry⟩ ⟨q, h, carry ++ [f s]⟩)
    (w : W) (ok : ∀ s ∈ w, s ∈ pass) :
    Path m (w.length * k) ⟨q, (w.length : Int) + h, w ++ carry⟩ ⟨q, h, carry ++ w.map f⟩ := by
  induction w with
  | nil => simp [Path, run]
  | cons s w ih =>
    have a := framed (ih (fun x hx => ok x (by simp [hx]))) [s] []
    have b := framed (one s (ok s (by simp))) [] (w.map f)
    simp [frame] at a b
    simpa [Nat.add_mul, List.append_assoc, Int.add_assoc, Int.add_comm, Int.add_left_comm] using join a b

/-! ## Symbol Counting Helpers (for exact `Sigma >= #_count` bounds) -/

def countSym (s : Nat) (w : W) : Nat :=
  w.countP (fun x => x == s)

abbrev countOnes (w : W) : Nat := countSym 1 w

theorem countSym_append (s : Nat) (u v : W) :
    countSym s (u ++ v) = countSym s u + countSym s v := by
  simp [countSym, List.countP_append]

theorem countSym_reverse (s : Nat) (w : W) :
    countSym s w.reverse = countSym s w := by
  simp [countSym, List.countP_reverse]

/-! ## ValidTargets & `haltLift` Lifting Lemmas -/

/-- Every non-halting transition of `bm` targets a valid state `< bm.length`. -/
def ValidTargets (bm : TM) : Prop :=
  ∀ (q : Nat) (row : List (Option Act)) (s : Nat) (a : Act) (q' : Nat),
    bm[q]? = some row → row[s]? = some (some a) → a.next = some q' → q' < bm.length

theorem step_to_haltLift {bm : TM} (hwf : ValidTargets bm)
    {c c' : C} (hs : step bm c = some c') :
    step (haltLift bm) c = some c' := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : bm[c.q]? with
    | none => simp [hr] at hs
    | some row =>
      cases ha : row[s]? with
      | none => simp [hr, ha] at hs
      | some oact =>
        cases oact with
        | none => simp [hr, ha] at hs
        | some act =>
          cases hnx : act.next with
          | none => simp [hr, ha, hnx] at hs
          | some q' =>
            have hqlt : q' < bm.length := hwf c.q row s act q' hr ha hnx
            simp [hr, ha, hnx] at hs
            subst c'
            simp [step, haltLift, hneg, he, hr, ha, hnx, hqlt]

theorem path_to_haltLift {bm : TM} (hwf : ValidTargets bm)
    {k : Nat} {a b : C} (hp : Path bm k a b) :
    Path (haltLift bm) k a b := by
  induction k generalizing a with
  | zero => simpa [Path, run] using hp
  | succ k ih =>
    cases e : step bm a with
    | none => simp [Path, run, e] at hp
    | some v =>
      have e' := step_to_haltLift hwf e
      simpa [Path, run, e'] using ih (by simpa [Path, run, e] using hp)

/-! ## State-Invariant Paths & Algebraic Core Closure -/

/-- Run `m` for `k` steps while enforcing `ok q = true` at EVERY visited state (start, intermediate, and end). -/
def runAvoiding (m : TM) (ok : Nat → Bool) : Nat → C → Option C
  | 0, c => if ok c.q then some c else none
  | n + 1, c => if ok c.q then (step m c).bind (runAvoiding m ok n) else none

abbrev PathAvoiding (m : TM) (ok : Nat → Bool) (k : Nat) (a b : C) :=
  runAvoiding m ok k a = some b

theorem PathAvoiding.toPath {m ok k a b} (h : PathAvoiding m ok k a b) : Path m k a b := by
  induction k generalizing a with
  | zero =>
    simp only [PathAvoiding, runAvoiding] at h
    split at h
    · simpa [Path, run] using h
    · cases h
  | succ k ih =>
    simp only [PathAvoiding, runAvoiding] at h
    split at h
    · cases e : step m a with
      | none => simp [e] at h
      | some v =>
        simp only [e, Option.bind_some] at h
        simpa [Path, run, e] using ih h
    · cases h

theorem PathAvoiding.start_ok {m ok k a b} (h : PathAvoiding m ok k a b) : ok a.q = true := by
  cases k with
  | zero =>
    simp only [PathAvoiding, runAvoiding] at h
    split at h <;> simp_all
  | succ k =>
    simp only [PathAvoiding, runAvoiding] at h
    split at h <;> simp_all

theorem PathAvoiding.end_ok {m ok k a b} (h : PathAvoiding m ok k a b) : ok b.q = true := by
  induction k generalizing a with
  | zero =>
    simp only [PathAvoiding, runAvoiding] at h
    split at h
    · cases h; assumption
    · cases h
  | succ k ih =>
    simp only [PathAvoiding, runAvoiding] at h
    split at h
    · cases e : step m a with
      | none => simp [e] at h
      | some v =>
        simp only [e, Option.bind_some] at h
        exact ih h
    · cases h

theorem joinAvoiding {m ok a b c k j}
    (x : PathAvoiding m ok k a b) (y : PathAvoiding m ok j b c) :
    PathAvoiding m ok (k + j) a c := by
  induction k generalizing a with
  | zero =>
    simp only [PathAvoiding, runAvoiding] at x
    split at x
    · cases x; simpa using y
    · cases x
  | succ k ih =>
    simp only [PathAvoiding, runAvoiding] at x
    split at x
    · next hok =>
      cases e : step m a with
      | none => simp [e] at x
      | some v =>
        simp only [e, Option.bind_some] at x
        simpa [PathAvoiding, Nat.succ_add, runAvoiding, hok, e] using ih x
    · cases x

theorem framedAvoiding {m ok k c c'} (h : PathAvoiding m ok k c c') (l r : W) :
    PathAvoiding m ok k (frame l r c) (frame l r c') := by
  induction k generalizing c with
  | zero =>
    simp only [PathAvoiding, runAvoiding] at h ⊢
    split at h
    · next hok =>
      cases h
      simp [frame, hok]
    · cases h
  | succ k ih =>
    simp only [PathAvoiding, runAvoiding] at h ⊢
    split at h
    · next hok =>
      cases e : step m c with
      | none => simp [e] at h
      | some v =>
        simp only [e, Option.bind_some] at h
        have hf : step m (frame l r c) = some (frame l r v) := frame1 e l r
        rw [show (frame l r c).q = c.q from rfl, hok]
        simp only [↓reduceIte, hf, Option.bind_some]
        exact ih h
    · cases h

/-- `CoreClosedExceptSlot m okState okSlot`: every non-halting transition out of an `okState` state
    whose `(q, s)` satisfies `okSlot q s = true` lands in an `okState` state. -/
def CoreClosedExceptSlot (m : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool) : Prop :=
  ∀ (q : Nat) (row : List (Option Act)) (s : Nat) (a : Act) (q' : Nat),
    okState q = true →
    okSlot q s = true →
    m[q]? = some row →
    row[s]? = some (some a) →
    a.next = some q' →
    okState q' = true

/-- Boolean decision procedure for `CoreClosedExceptSlot` on finite `TM`s. -/
def checkCoreClosedExceptSlot (m : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool) : Bool :=
  (List.range m.length).all fun q =>
    if okState q then
      match m[q]? with
      | none => true
      | some row =>
        (List.range row.length).all fun s =>
          if okSlot q s then
            match row[s]? with
            | none => true
            | some none => true
            | some (some a) =>
              match a.next with
              | none => true
              | some q' => okState q'
          else true
    else true

theorem checkCoreClosedExceptSlot_sound {m : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    (h : checkCoreClosedExceptSlot m okState okSlot = true) :
    CoreClosedExceptSlot m okState okSlot := by
  intro q row s a q' hok hsl hr ha hnx
  have hqlt : q < m.length := (List.getElem?_eq_some_iff.mp hr).choose
  have hqmem : q ∈ List.range m.length := List.mem_range.mpr hqlt
  have hallq := List.all_eq_true.mp h q hqmem
  simp only [hok, ↓reduceIte, hr] at hallq
  have hslt : s < row.length := (List.getElem?_eq_some_iff.mp ha).choose
  have hsmem : s ∈ List.range row.length := List.mem_range.mpr hslt
  have halls := List.all_eq_true.mp hallq s hsmem
  simpa [hsl, ha, hnx] using halls

/-! ## Slot-Aware Invariant Paths (`PathAvoidingSlot`) -/

/-- Slot-aware invariant runner: enforces `okState c.q = true` at every visited state AND
    `okSlot c.q s = true` at every executed transition `(c.q, s)`. -/
def runAvoidingSlot (m : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool) : Nat → C → Option C
  | 0, c => if okState c.q then some c else none
  | n + 1, c =>
    if okState c.q then
      if c.h < 0 then none else
      match c.w[c.h.toNat]? with
      | none => none
      | some s =>
        if okSlot c.q s then
          (step m c).bind (runAvoidingSlot m okState okSlot n)
        else none
    else none

abbrev PathAvoidingSlot (m : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool) (k : Nat) (a b : C) :=
  runAvoidingSlot m okState okSlot k a = some b

theorem PathAvoidingSlot.toPath {m okState okSlot k a b}
    (h : PathAvoidingSlot m okState okSlot k a b) : Path m k a b := by
  induction k generalizing a with
  | zero =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at h
    split at h
    · simpa [Path, run] using h
    · cases h
  | succ k ih =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at h
    split at h
    · split at h
      · cases h
      · cases he : a.w[a.h.toNat]? with
        | none => simp [he] at h
        | some s =>
          simp only [he] at h
          split at h
          · cases es : step m a with
            | none => simp [es] at h
            | some v =>
              simp only [es, Option.bind_some] at h
              simpa [Path, run, es] using ih h
          · cases h
    · cases h

theorem PathAvoidingSlot.toPathAvoiding {m okState okSlot k a b}
    (h : PathAvoidingSlot m okState okSlot k a b) : PathAvoiding m okState k a b := by
  induction k generalizing a with
  | zero =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at h
    simpa [PathAvoiding, runAvoiding] using h
  | succ k ih =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at h
    split at h
    · next hok =>
      split at h
      · cases h
      · cases he : a.w[a.h.toNat]? with
        | none => simp [he] at h
        | some s =>
          simp only [he] at h
          split at h
          · cases es : step m a with
            | none => simp [es] at h
            | some v =>
              simp only [es, Option.bind_some] at h
              simpa [PathAvoiding, runAvoiding, hok, es] using ih h
          · cases h
    · cases h

theorem PathAvoidingSlot.start_ok {m okState okSlot k a b}
    (h : PathAvoidingSlot m okState okSlot k a b) : okState a.q = true :=
  h.toPathAvoiding.start_ok

theorem PathAvoidingSlot.end_ok {m okState okSlot k a b}
    (h : PathAvoidingSlot m okState okSlot k a b) : okState b.q = true :=
  h.toPathAvoiding.end_ok

theorem joinAvoidingSlot {m okState okSlot a b c k j}
    (x : PathAvoidingSlot m okState okSlot k a b) (y : PathAvoidingSlot m okState okSlot j b c) :
    PathAvoidingSlot m okState okSlot (k + j) a c := by
  induction k generalizing a with
  | zero =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at x
    split at x
    · cases x; simpa using y
    · cases x
  | succ k ih =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at x
    split at x
    · next hok =>
      split at x
      · cases x
      · next hnn =>
        cases he : a.w[a.h.toNat]? with
        | none => simp [he] at x
        | some s =>
          simp only [he] at x
          split at x
          · next hsl =>
            cases es : step m a with
            | none => simp [es] at x
            | some v =>
              simp only [es, Option.bind_some] at x
              simpa [PathAvoidingSlot, Nat.succ_add, runAvoidingSlot, hok, hnn, he, hsl, es] using ih x
          · cases x
    · cases x

theorem framedAvoidingSlot {m okState okSlot k c c'}
    (h : PathAvoidingSlot m okState okSlot k c c') (l r : W) :
    PathAvoidingSlot m okState okSlot k (frame l r c) (frame l r c') := by
  induction k generalizing c with
  | zero =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at h ⊢
    split at h
    · next hok => cases h; simp [frame, hok]
    · cases h
  | succ k ih =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at h ⊢
    split at h
    · next hok =>
      split at h
      · cases h
      · next hnn =>
        cases he : c.w[c.h.toNat]? with
        | none => simp [he] at h
        | some s =>
          simp only [he] at h
          split at h
          · next hsl =>
            cases es : step m c with
            | none => simp [es] at h
            | some v =>
              simp only [es, Option.bind_some] at h
              have hlt : c.h.toNat < c.w.length := (List.getElem?_eq_some_iff.mp he).choose
              have hnn' : ¬ ((l.length : Int) + c.h < 0) := by omega
              have hidx : ((l.length : Int) + c.h).toNat = l.length + c.h.toNat := by omega
              have he' : (l ++ (c.w ++ r))[((l.length : Int) + c.h).toNat]? = some s := by
                rw [hidx, List.getElem?_append_right (by omega : l.length ≤ l.length + c.h.toNat)]
                simp [List.getElem?_append_left hlt, he]
              have hf : step m (frame l r c) = some (frame l r v) := frame1 es l r
              rw [show (frame l r c).q = c.q from rfl, hok]
              simp only [↓reduceIte, show (frame l r c).h = (l.length : Int) + c.h from rfl, hnn',
                         show (frame l r c).w = l ++ (c.w ++ r) from rfl, he', hsl, hf, Option.bind_some]
              exact ih h
          · cases h
    · cases h

theorem pathAvoidingSlot_to_haltLift {bm : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    (hwf : ValidTargets bm) {k : Nat} {a b : C}
    (hp : PathAvoidingSlot bm okState okSlot k a b) :
    PathAvoidingSlot (haltLift bm) (fun q => okState q || q == bm.length) okSlot k a b := by
  induction k generalizing a with
  | zero =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at hp ⊢
    split at hp
    · next hok =>
      cases hp
      simp [hok]
    · cases hp
  | succ k ih =>
    simp only [PathAvoidingSlot, runAvoidingSlot] at hp ⊢
    split at hp
    · next hok =>
      split at hp
      · cases hp
      · next hnn =>
        cases he : a.w[a.h.toNat]? with
        | none => simp [he] at hp
        | some s =>
          simp only [he] at hp
          split at hp
          · next hsl =>
            cases es : step bm a with
            | none => simp [es] at hp
            | some v =>
              simp only [es, Option.bind_some] at hp
              have es' := step_to_haltLift hwf es
              simp only [hok, Bool.true_or, ↓reduceIte, hnn, hsl, es', Option.bind_some]
              exact ih hp
          · cases hp
    · cases hp

/-! ## Generic O(1) Zipper Evaluator & Binary-Exponentiation Reflective Runner -/

structure ZipCfg (Q S : Type) where
  q : Q
  l : List S   -- reversed left tape (head of `l` is immediately left of `cur`)
  cur : S      -- symbol currently under the head
  r : List S   -- right tape (head of `r` is immediately right of `cur`)
  deriving DecidableEq, Repr

structure ZipAct (Q S : Type) where
  write : S
  right : Bool
  next : Q
  deriving DecidableEq, Repr

def ZipCfg.toC {Q S : Type} (qToNat : Q → Nat) (sToNat : S → Nat) (z : ZipCfg Q S) : C :=
  ⟨qToNat z.q, (z.l.length : Int), z.l.reverse.map sToNat ++ (sToNat z.cur :: z.r.map sToNat)⟩

def stepZ {Q S : Type} (delta : Q → S → Option (ZipAct Q S)) (z : ZipCfg Q S) : Option (ZipCfg Q S) :=
  match delta z.q z.cur with
  | none => none
  | some a =>
    if a.right then
      match z.r with
      | [] => none
      | nr :: rs => some ⟨a.next, a.write :: z.l, nr, rs⟩
    else
      match z.l with
      | [] => none
      | nl :: ls => some ⟨a.next, ls, nl, a.write :: z.r⟩

def DeltaZSound {Q S : Type} (m : TM) (qToNat : Q → Nat) (sToNat : S → Nat)
    (delta : Q → S → Option (ZipAct Q S)) : Prop :=
  ∀ q s a,
    delta q s = some a →
    (m[qToNat q]?.bind (fun row => row[sToNat s]?)).join =
      some ⟨sToNat a.write, a.right, some (qToNat a.next)⟩

theorem stepZ_sound {Q S : Type} {m : TM} {qToNat : Q → Nat} {sToNat : S → Nat}
    {delta : Q → S → Option (ZipAct Q S)} (hsound : DeltaZSound m qToNat sToNat delta)
    {z z' : ZipCfg Q S} (hstep : stepZ delta z = some z') :
    step m (z.toC qToNat sToNat) = some (z'.toC qToNat sToNat) := by
  unfold stepZ at hstep
  cases hd : delta z.q z.cur with
  | none => simp [hd] at hstep
  | some a =>
    simp only [hd] at hstep
    have hlu := hsound z.q z.cur a hd
    cases hr : m[qToNat z.q]? with
    | none => simp [hr] at hlu
    | some row =>
      cases ha : row[sToNat z.cur]? with
      | none => simp [hr, ha] at hlu
      | some oact =>
        cases oact with
        | none => simp [hr, ha] at hlu
        | some act =>
          simp only [hr, Option.bind_some, ha, Option.join_some, Option.some.injEq] at hlu
          have hact : act = ⟨sToNat a.write, a.right, some (qToNat a.next)⟩ := hlu
          subst hact
          have hstepC : step m (z.toC qToNat sToNat) =
              some ⟨qToNat a.next, (z.l.length : Int) + (if a.right then 1 else -1),
                    z.l.reverse.map sToNat ++ (sToNat a.write :: z.r.map sToNat)⟩ := by
            simp [ZipCfg.toC, step, hr, ha]
          cases hdir : a.right with
          | true =>
            simp only [hdir, ↓reduceIte] at hstep hstepC
            cases hz : z.r with
            | nil => simp [hz] at hstep
            | cons nr rs =>
              simp only [hz, Option.some.injEq] at hstep
              subst z'
              rw [hstepC]
              simp [ZipCfg.toC, hz, List.reverse_cons, List.map_append, List.append_assoc]
          | false =>
            simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hstep hstepC
            cases hz : z.l with
            | nil => simp [hz] at hstep
            | cons nl ls =>
              simp only [hz, Option.some.injEq] at hstep
              subst z'
              rw [hstepC]
              simp only [ZipCfg.toC, hz, List.length_cons, List.reverse_cons, List.map_append,
                         List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
                         List.nil_append, Option.some.injEq, C.mk.injEq, true_and, and_true]
              omega

/-- Binary-exponentiation stepper: `iterZ2 delta k` performs `2^k` steps with recursion depth `k`. -/
def iterZ2 {Q S : Type} (delta : Q → S → Option (ZipAct Q S)) : Nat → ZipCfg Q S → Option (ZipCfg Q S)
  | 0, z => stepZ delta z
  | k + 1, z => (iterZ2 delta k z).bind (iterZ2 delta k)

theorem iterZ2_sound {Q S : Type} {m : TM} {qToNat : Q → Nat} {sToNat : S → Nat}
    {delta : Q → S → Option (ZipAct Q S)} (hsound : DeltaZSound m qToNat sToNat delta)
    (k : Nat) {z z' : ZipCfg Q S} (h : iterZ2 delta k z = some z') :
    Path m (2 ^ k) (z.toC qToNat sToNat) (z'.toC qToNat sToNat) := by
  induction k generalizing z z' with
  | zero =>
    simpa [iterZ2, Path, run] using stepZ_sound hsound h
  | succ k ih =>
    simp only [iterZ2] at h
    cases hm : iterZ2 delta k z with
    | none => simp [hm] at h
    | some mid =>
      simp only [hm, Option.bind_some] at h
      have p1 := ih hm
      have p2 := ih h
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by omega]
      exact join p1 p2

/-- Run an arbitrary exact step count given as a list of powers of 2. -/
def runZPowers {Q S : Type} (delta : Q → S → Option (ZipAct Q S)) :
    List Nat → ZipCfg Q S → Option (ZipCfg Q S)
  | [], z => some z
  | k :: ks, z => (iterZ2 delta k z).bind (runZPowers delta ks)

def sumPowers : List Nat → Nat
  | [] => 0
  | k :: ks => 2 ^ k + sumPowers ks

theorem runZPowers_sound {Q S : Type} {m : TM} {qToNat : Q → Nat} {sToNat : S → Nat}
    {delta : Q → S → Option (ZipAct Q S)} (hsound : DeltaZSound m qToNat sToNat delta)
    (ks : List Nat) {z z' : ZipCfg Q S} (h : runZPowers delta ks z = some z') :
    Path m (sumPowers ks) (z.toC qToNat sToNat) (z'.toC qToNat sToNat) := by
  induction ks generalizing z z' with
  | nil =>
    simp only [runZPowers, Option.some.injEq] at h
    subst z'
    rfl
  | cons k ks ih =>
    simp only [runZPowers] at h
    cases hm : iterZ2 delta k z with
    | none => simp [hm] at h
    | some mid =>
      simp only [hm, Option.bind_some] at h
      exact join (iterZ2_sound hsound k hm) (ih h)

/-- Slot-avoiding soundness for zipper transitions: every defined transition of `delta`
    starts from an allowed `(state, sym)` slot and lands in an allowed `state`. -/
def DeltaZSoundSlot {Q S : Type} (m : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool)
    (qToNat : Q → Nat) (sToNat : S → Nat) (delta : Q → S → Option (ZipAct Q S)) : Prop :=
  ∀ q s a,
    delta q s = some a →
    okState (qToNat q) = true ∧
    okSlot (qToNat q) (sToNat s) = true ∧
    okState (qToNat a.next) = true ∧
    (m[qToNat q]?.bind (fun row => row[sToNat s]?)).join =
      some ⟨sToNat a.write, a.right, some (qToNat a.next)⟩

theorem stepZ_sound_slot {Q S : Type} {m : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    {qToNat : Q → Nat} {sToNat : S → Nat} {delta : Q → S → Option (ZipAct Q S)}
    (hsound : DeltaZSoundSlot m okState okSlot qToNat sToNat delta)
    {z z' : ZipCfg Q S} (hstep : stepZ delta z = some z') :
    PathAvoidingSlot m okState okSlot 1 (z.toC qToNat sToNat) (z'.toC qToNat sToNat) := by
  have hsound0 : DeltaZSound m qToNat sToNat delta := fun q s a h => (hsound q s a h).2.2.2
  have hs := stepZ_sound hsound0 hstep
  unfold stepZ at hstep
  cases hd : delta z.q z.cur with
  | none => simp [hd] at hstep
  | some a =>
    simp only [hd] at hstep
    obtain ⟨hokq, hoksl, hokn, _⟩ := hsound z.q z.cur a hd
    have hq' : z'.q = a.next := by
      cases hdir : a.right with
      | true =>
        simp only [hdir, ↓reduceIte] at hstep
        cases hr : z.r with
        | nil => simp [hr] at hstep
        | cons nr rs => simp only [hr, Option.some.injEq] at hstep; subst z'; rfl
      | false =>
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hl : z.l with
        | nil => simp [hl] at hstep
        | cons nl ls => simp only [hl, Option.some.injEq] at hstep; subst z'; rfl
    have hget : (z.toC qToNat sToNat).w[(z.toC qToNat sToNat).h.toNat]? = some (sToNat z.cur) := by
      simp [ZipCfg.toC]
    have hnn : ¬ ((z.toC qToNat sToNat).h < 0) := by
      simp [ZipCfg.toC]
    simp only [PathAvoidingSlot, runAvoidingSlot]
    rw [show (z.toC qToNat sToNat).q = qToNat z.q from rfl, hokq]
    simp only [↓reduceIte, hnn, hget, hoksl, hs, Option.bind_some]
    rw [show (z'.toC qToNat sToNat).q = qToNat z'.q from rfl, hq', hokn]
    simp

theorem iterZ2_sound_slot {Q S : Type} {m : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    {qToNat : Q → Nat} {sToNat : S → Nat} {delta : Q → S → Option (ZipAct Q S)}
    (hsound : DeltaZSoundSlot m okState okSlot qToNat sToNat delta)
    (k : Nat) {z z' : ZipCfg Q S} (h : iterZ2 delta k z = some z') :
    PathAvoidingSlot m okState okSlot (2 ^ k) (z.toC qToNat sToNat) (z'.toC qToNat sToNat) := by
  induction k generalizing z z' with
  | zero => exact stepZ_sound_slot hsound h
  | succ k ih =>
    simp only [iterZ2] at h
    cases hm : iterZ2 delta k z with
    | none => simp [hm] at h
    | some mid =>
      simp only [hm, Option.bind_some] at h
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by omega]
      exact joinAvoidingSlot (ih hm) (ih h)

theorem runZPowers_sound_slot {Q S : Type} {m : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    {qToNat : Q → Nat} {sToNat : S → Nat} {delta : Q → S → Option (ZipAct Q S)}
    (hsound : DeltaZSoundSlot m okState okSlot qToNat sToNat delta)
    (ks : List Nat) {z z' : ZipCfg Q S} (hok0 : okState (qToNat z.q) = true)
    (h : runZPowers delta ks z = some z') :
    PathAvoidingSlot m okState okSlot (sumPowers ks) (z.toC qToNat sToNat) (z'.toC qToNat sToNat) := by
  induction ks generalizing z z' with
  | nil =>
    simp only [runZPowers, Option.some.injEq] at h
    subst z'
    simp [PathAvoidingSlot, runAvoidingSlot, sumPowers, ZipCfg.toC, hok0]
  | cons k ks ih =>
    simp only [runZPowers] at h
    cases hm : iterZ2 delta k z with
    | none => simp [hm] at h
    | some mid =>
      simp only [hm, Option.bind_some] at h
      have p1 := iterZ2_sound_slot hsound k hm
      have hokm : okState (qToNat mid.q) = true := p1.end_ok
      exact joinAvoidingSlot p1 (ih hokm h)

end MacroReturn

open MacroReturn

namespace BPSSMacro

set_option maxRecDepth 64000

/-! ## Alphabet Constants -/

abbrev sDot  : Nat := 0  -- '.' : orig 00, mir 00
abbrev sO    : Nat := 1  -- 'O' : orig 01, mir 10
abbrev sC    : Nat := 2  -- 'C' : orig 10, mir 01
abbrev sHash : Nat := 3  -- '#' : orig 11, mir 11

/-! ## Part 1: Exact `15×4` `BPSS_H15_s1` Macro-TM & Exact `P1`-Split `bpss16Macro` -/

-- State indices in `bpss15Macro` (0..14)
abbrev q15S0   : Nat := 0
abbrev q15S1   : Nat := 1
abbrev q15M    : Nat := 2
abbrev q15CHK  : Nat := 3
abbrev q15F0   : Nat := 4
abbrev q15F1   : Nat := 5
abbrev q15B    : Nat := 6
abbrev q15P0   : Nat := 7
abbrev q15P1   : Nat := 8
abbrev q15F0S  : Nat := 9
abbrev q15KC   : Nat := 10
abbrev q15G    : Nat := 11
abbrev q15P    : Nat := 12
abbrev q15FCP  : Nat := 13
abbrev q15R    : Nat := 14

-- State indices in `bpss16Macro` (0..15)
abbrev qS0    : Nat := 0
abbrev qS1    : Nat := 1
abbrev qM     : Nat := 2
abbrev qCHK   : Nat := 3
abbrev qF0    : Nat := 4
abbrev qF1    : Nat := 5
abbrev qB     : Nat := 6
abbrev qP0    : Nat := 7
abbrev qP1CHK : Nat := 8
abbrev qP1F1  : Nat := 9
abbrev qF0S   : Nat := 10
abbrev qKC    : Nat := 11
abbrev qG     : Nat := 12
abbrev qP     : Nat := 13
abbrev qFCP   : Nat := 14
abbrev qR     : Nat := 15

/-- Exact `15×4` `BPSS_H15_s1` destructive-`#` Buchholz / Pair-Sequence macro-TM.
    Row order: `S0, S1, M, CHK, F0, F1, B, P0, P1, F0_S, K_C, G, P, F_CP, R`.
    Column order: `. (0), O (1), C (2), # (3)`.
    Unique halt slot: `(S1, .) = some ⟨0, false, none⟩`. -/
def bpss15Macro : TM := [
  -- 0: S0
  [some ⟨2, false, some 14⟩, some ⟨0, false, some 1⟩,  some ⟨3, false, some 0⟩,  some ⟨0, false, some 1⟩],
  -- 1: S1 (unique halt: S1:. -> Z)
  [some ⟨0, false, none⟩,    some ⟨0, false, some 2⟩,  some ⟨3, false, some 2⟩,  some ⟨0, false, some 2⟩],
  -- 2: M
  [some ⟨0, true,  some 12⟩, some ⟨1, false, some 3⟩,  some ⟨3, false, some 2⟩,  some ⟨1, false, some 3⟩],
  -- 3: CHK
  [some ⟨0, true,  some 7⟩,  some ⟨3, true,  some 8⟩,  some ⟨2, true,  some 7⟩,  some ⟨3, true,  some 8⟩],
  -- 4: F0
  [some ⟨1, true,  some 7⟩,  some ⟨1, true,  some 4⟩,  some ⟨2, true,  some 4⟩,  some ⟨2, false, some 6⟩],
  -- 5: F1
  [some ⟨0, true,  some 8⟩,  some ⟨1, true,  some 5⟩,  some ⟨2, true,  some 5⟩,  some ⟨2, false, some 6⟩],
  -- 6: B
  [some ⟨0, false, some 6⟩,  some ⟨1, false, some 6⟩,  some ⟨2, false, some 6⟩,  some ⟨1, false, some 2⟩],
  -- 7: P0
  [some ⟨3, false, some 14⟩, some ⟨3, true,  some 9⟩,  none,                    some ⟨1, false, some 10⟩],
  -- 8: P1
  [some ⟨0, false, some 6⟩,  some ⟨1, true,  some 11⟩, none,                    some ⟨1, false, some 0⟩],
  -- 9: F0_S
  [none,                     none,                     none,                    some ⟨2, true,  some 4⟩],
  -- 10: K_C
  [none,                     some ⟨2, false, some 14⟩, none,                    none],
  -- 11: G
  [none,                     some ⟨3, true,  some 12⟩, some ⟨0, true,  some 13⟩, some ⟨2, true,  some 5⟩],
  -- 12: P
  [some ⟨3, false, some 0⟩,  some ⟨1, true,  some 12⟩, some ⟨2, true,  some 12⟩, some ⟨1, false, some 14⟩],
  -- 13: F_CP
  [some ⟨2, false, some 14⟩, some ⟨1, true,  some 13⟩, some ⟨2, true,  some 13⟩, some ⟨2, false, some 14⟩],
  -- 14: R
  [some ⟨2, true,  some 11⟩, some ⟨1, false, some 14⟩, some ⟨2, false, some 14⟩, some ⟨1, true,  some 11⟩]
]

/-- Exact `P1`-split `16×4` representation of `BPSS_H15_s1` matching the binary ports of
    `BB42_BHO_TNF`: `P1` is split into `P1_CHK` (reading `O`, port `E:1`)
    and `P1_F1` (reading `.` or `#`, port `f:1`). Preserves all `50 + 1 = 51` active transitions. -/
def bpss16Macro : TM := [
  -- 0: S0
  [some ⟨2, false, some 15⟩, some ⟨0, false, some 1⟩,  some ⟨3, false, some 0⟩,  some ⟨0, false, some 1⟩],
  -- 1: S1 (unique halt: S1:. -> Z)
  [some ⟨0, false, none⟩,    some ⟨0, false, some 2⟩,  some ⟨3, false, some 2⟩,  some ⟨0, false, some 2⟩],
  -- 2: M
  [some ⟨0, true,  some 13⟩, some ⟨1, false, some 3⟩,  some ⟨3, false, some 2⟩,  some ⟨1, false, some 3⟩],
  -- 3: CHK
  [some ⟨0, true,  some 7⟩,  some ⟨3, true,  some 8⟩,  some ⟨2, true,  some 7⟩,  some ⟨3, true,  some 8⟩],
  -- 4: F0
  [some ⟨1, true,  some 7⟩,  some ⟨1, true,  some 4⟩,  some ⟨2, true,  some 4⟩,  some ⟨2, false, some 6⟩],
  -- 5: F1
  [some ⟨0, true,  some 9⟩,  some ⟨1, true,  some 5⟩,  some ⟨2, true,  some 5⟩,  some ⟨2, false, some 6⟩],
  -- 6: B
  [some ⟨0, false, some 6⟩,  some ⟨1, false, some 6⟩,  some ⟨2, false, some 6⟩,  some ⟨1, false, some 2⟩],
  -- 7: P0
  [some ⟨3, false, some 15⟩, some ⟨3, true,  some 10⟩, none,                    some ⟨1, false, some 11⟩],
  -- 8: P1_CHK (entered from CHK on O/#; only reads O)
  [none,                     some ⟨1, true,  some 12⟩, none,                    none],
  -- 9: P1_F1 (entered from F1 on .; reads . or #)
  [some ⟨0, false, some 6⟩,  none,                     none,                    some ⟨1, false, some 0⟩],
  -- 10: F0_S
  [none,                     none,                     none,                    some ⟨2, true,  some 4⟩],
  -- 11: K_C
  [none,                     some ⟨2, false, some 15⟩, none,                    none],
  -- 12: G
  [none,                     some ⟨3, true,  some 13⟩, some ⟨0, true,  some 14⟩, some ⟨2, true,  some 5⟩],
  -- 13: P
  [some ⟨3, false, some 0⟩,  some ⟨1, true,  some 13⟩, some ⟨2, true,  some 13⟩, some ⟨1, false, some 15⟩],
  -- 14: F_CP
  [some ⟨2, false, some 15⟩, some ⟨1, true,  some 14⟩, some ⟨2, true,  some 14⟩, some ⟨2, false, some 15⟩],
  -- 15: R
  [some ⟨2, true,  some 12⟩, some ⟨1, false, some 15⟩, some ⟨2, false, some 15⟩, some ⟨1, true,  some 12⟩]
]

def countActiveNonHalt (m : TM) : Nat :=
  (m.flatMap (fun row => row.filter (fun o => match o with | some a => a.next.isSome | none => false))).length

def countExplicitHalts (m : TM) : Nat :=
  (m.flatMap (fun row => row.filter (fun o => match o with | some a => a.next.isNone | none => false))).length

def countUnusedSlots (m : TM) : Nat :=
  (m.flatMap (fun row => row.filter (fun o => o.isNone))).length

/-- `bpss15Macro` has exactly `15 × 4 = 60` slots: `50` active non-halting transitions,
    `1` explicit halt (`S1:. -> Z`), and `9` unused slots. -/
theorem bpss15Macro_well_formed :
    bpss15Macro.length = 15 ∧
    bpss15Macro.all (fun row => row.length == 4) = true ∧
    countActiveNonHalt bpss15Macro = 50 ∧
    countExplicitHalts bpss15Macro = 1 ∧
    countUnusedSlots bpss15Macro = 9 ∧
    (bpss15Macro[q15S1]?.bind (fun row => row[sDot]?)).join = some ⟨0, false, none⟩ := by
  decide

/-- `bpss16Macro` has exactly `16 × 4 = 64` slots: the identical `50` active non-halting transitions,
    `1` explicit halt (`S1:. -> Z`), and `13` unused slots (`P1` partitioned into `P1_CHK` + `P1_F1`). -/
theorem bpss16Macro_well_formed :
    bpss16Macro.length = 16 ∧
    bpss16Macro.all (fun row => row.length == 4) = true ∧
    countActiveNonHalt bpss16Macro = 50 ∧
    countExplicitHalts bpss16Macro = 1 ∧
    countUnusedSlots bpss16Macro = 13 ∧
    (bpss16Macro[qS1]?.bind (fun row => row[sDot]?)).join = some ⟨0, false, none⟩ := by
  decide

/-! ### Exact 1-to-1 Quotient Correspondence Between `bpss16Macro` and `15×4` `bpss15Macro` -/

def q16To15 : Nat → Nat
  | 0  => 0   -- S0
  | 1  => 1   -- S1
  | 2  => 2   -- M
  | 3  => 3   -- CHK
  | 4  => 4   -- F0
  | 5  => 5   -- F1
  | 6  => 6   -- B
  | 7  => 7   -- P0
  | 8  => 8   -- P1_CHK -> P1
  | 9  => 8   -- P1_F1  -> P1
  | 10 => 9   -- F0_S
  | 11 => 10  -- K_C
  | 12 => 11  -- G
  | 13 => 12  -- P
  | 14 => 13  -- F_CP
  | 15 => 14  -- R
  | n  => n

def projCfg16 (c : C) : C := ⟨q16To15 c.q, c.h, c.w⟩

private def checkProj16To15 : Bool :=
  (List.range 16).all fun q =>
    (List.range 4).all fun s =>
      match (bpss16Macro[q]?.bind (fun row => row[s]?)).join with
      | none => true
      | some a16 =>
        match (bpss15Macro[q16To15 q]?.bind (fun row => row[s]?)).join with
        | none => false
        | some a15 =>
          a16.write == a15.write && a16.right == a15.right &&
          match a16.next, a15.next with
          | none, none => true
          | some n16, some n15 => q16To15 n16 == n15
          | _, _ => false

private theorem checkProj16To15_ok : checkProj16To15 = true := by decide

private theorem lookup16_proj {q s : Nat} {a16 : Act}
    (h : (bpss16Macro[q]?.bind (fun row => row[s]?)).join = some a16) :
    (bpss15Macro[q16To15 q]?.bind (fun row => row[s]?)).join =
      some ⟨a16.write, a16.right, a16.next.map q16To15⟩ := by
  have hq : q < 16 := by
    by_cases hlt : q < 16
    · exact hlt
    · have hge : bpss16Macro.length ≤ q := by simp [bpss16Macro]; omega
      simp [List.getElem?_eq_none hge] at h
  have hs : s < 4 := by
    by_cases hlt : s < 4
    · exact hlt
    · cases hr : bpss16Macro[q]? with
      | none => simp [hr] at h
      | some row =>
        have hlen : row.length = 4 := by
          have hm : row ∈ bpss16Macro := List.mem_of_getElem? hr
          have ha := List.all_eq_true.mp bpss16Macro_well_formed.2.1 row hm
          exact beq_iff_eq.mp ha
        have hnone : row[s]? = none := List.getElem?_eq_none (by omega)
        simp [hr, hnone] at h
  have h1 := List.all_eq_true.mp checkProj16To15_ok q (List.mem_range.mpr hq)
  have h2 := List.all_eq_true.mp h1 s (List.mem_range.mpr hs)
  simp only [h] at h2
  cases h15 : (bpss15Macro[q16To15 q]?.bind (fun row => row[s]?)).join with
  | none => simp [h15] at h2
  | some a15 =>
    simp only [h15] at h2
    rcases a16 with ⟨w16, r16, n16⟩
    rcases a15 with ⟨w15, r15, n15⟩
    cases n16 <;> cases n15 <;> simp_all

/-- Every single step of `bpss16Macro` projects verbatim to a single step of `15×4` `BPSS_H15_s1`
    with identical tape `w` and head `h`! -/
theorem bpss16_step_to_bpss15 {c c' : C} (hs : step bpss16Macro c = some c') :
    step bpss15Macro (projCfg16 c) = some (projCfg16 c') := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : bpss16Macro[c.q]? with
    | none => simp [hr] at hs
    | some row =>
      cases ha : row[s]? with
      | none => simp [hr, ha] at hs
      | some oact =>
        cases oact with
        | none => simp [hr, ha] at hs
        | some a16 =>
          cases hnx : a16.next with
          | none => simp [hr, ha, hnx] at hs
          | some q' =>
            simp [hr, ha, hnx] at hs
            subst c'
            have h16 : (bpss16Macro[c.q]?.bind (fun r => r[s]?)).join = some a16 := by
              simp [hr, ha]
            have h15 := lookup16_proj h16
            cases hr15 : bpss15Macro[q16To15 c.q]? with
            | none => simp [hr15] at h15
            | some row15 =>
              cases ha15 : row15[s]? with
              | none => simp [hr15, ha15] at h15
              | some oact15 =>
                cases oact15 with
                | none => simp [hr15, ha15] at h15
                | some a15 =>
                  simp only [hr15, Option.bind_some, ha15, Option.join_some, Option.some.injEq] at h15
                  subst a15
                  simp [step, projCfg16, hneg, he, hr15, ha15, hnx]

/-- Multi-step exact projection: every `Path bpss16Macro n c c'` is verbatim a `Path bpss15Macro n`
    on the `15×4` `BPSS_H15_s1` macro-TM! -/
theorem bpss16_path_to_bpss15 {n : Nat} {c c' : C} (hp : Path bpss16Macro n c c') :
    Path bpss15Macro n (projCfg16 c) (projCfg16 c') := by
  induction n generalizing c with
  | zero =>
    simp [Path, run] at hp
    subst c'
    rfl
  | succ n ih =>
    cases hs : step bpss16Macro c with
    | none => simp [Path, run, hs] at hp
    | some v =>
      have hs15 := bpss16_step_to_bpss15 hs
      simpa [Path, run, hs15] using ih (by simpa [Path, run, hs] using hp)

/-- Converse 1-step lifting: any `bpss15Macro` step from `projCfg16 c16` lifts identically to
    `bpss16Macro` from `c16` whenever `c16.q < 16` and (if in `P1`, `P1_CHK` reads `O` and `P1_F1`
    reads `.` or `#`). -/
theorem bpss15_step_to_bpss16 {c16 c15' : C}
    (hq16 : c16.q < 16)
    (hsplit :
      (c16.q = qP1CHK → c16.w[c16.h.toNat]? = some sO) ∧
      (c16.q = qP1F1 → c16.w[c16.h.toNat]? = some sDot ∨ c16.w[c16.h.toNat]? = some sHash))
    (hs15 : step bpss15Macro (projCfg16 c16) = some c15') :
    ∃ c16', step bpss16Macro c16 = some c16' ∧ projCfg16 c16' = c15' := by
  by_cases hneg : c16.h < 0
  · simp [step, projCfg16, hneg] at hs15
  cases he : c16.w[c16.h.toNat]? with
  | none => simp [step, projCfg16, hneg, he] at hs15
  | some s =>
    have hs : s < 4 := by
      by_cases hlt : s < 4
      · exact hlt
      · cases hr15 : bpss15Macro[q16To15 c16.q]? with
        | none => simp [step, projCfg16, hneg, he, hr15] at hs15
        | some row15 =>
          have hlen : row15.length = 4 := by
            have hm : row15 ∈ bpss15Macro := List.mem_of_getElem? hr15
            exact beq_iff_eq.mp (List.all_eq_true.mp bpss15Macro_well_formed.2.1 row15 hm)
          have hnone : row15[s]? = none := List.getElem?_eq_none (by omega)
          simp [step, projCfg16, hneg, he, hr15, hnone] at hs15
    have hcases :
        ∀ (q s : Nat), q < 16 → s < 4 →
          (q = qP1CHK → s = sO) →
          (q = qP1F1 → s = sDot ∨ s = sHash) →
          ∀ a15 q15',
            (bpss15Macro[q16To15 q]?.bind (fun r => r[s]?)).join = some a15 →
            a15.next = some q15' →
            ∃ q16',
              (bpss16Macro[q]?.bind (fun r => r[s]?)).join = some ⟨a15.write, a15.right, some q16'⟩ ∧
              q16To15 q16' = q15' := by
      intro q s hq hs hc1 hc2 a15 q15' hlu hnx
      have hchk :
          ((List.range 16).all fun q =>
            (List.range 4).all fun s =>
              if (q == qP1CHK && s != sO) || (q == qP1F1 && s != sDot && s != sHash) then true
              else
                match (bpss15Macro[q16To15 q]?.bind (fun r => r[s]?)).join with
                | none => true
                | some a15 =>
                  match a15.next with
                  | none => true
                  | some q15' =>
                    match (bpss16Macro[q]?.bind (fun r => r[s]?)).join with
                    | some a16 =>
                      a16.write == a15.write && a16.right == a15.right &&
                      match a16.next with
                      | some q16' => q16To15 q16' == q15'
                      | none => false
                    | none => false) = true := by decide
      have h1 := List.all_eq_true.mp hchk q (List.mem_range.mpr hq)
      have h2 := List.all_eq_true.mp h1 s (List.mem_range.mpr hs)
      have hguard : ((q == qP1CHK && s != sO) || (q == qP1F1 && s != sDot && s != sHash)) = false := by
        cases hq8 : (q == qP1CHK) <;> cases hq9 : (q == qP1F1) <;> simp
        · have : q = qP1F1 := beq_iff_eq.mp hq9
          rcases hc2 this with rfl | rfl <;> decide
        · have : q = qP1CHK := beq_iff_eq.mp hq8
          have := hc1 this; subst this; decide
        · have h8 := beq_iff_eq.mp hq8
          have h9 := beq_iff_eq.mp hq9
          omega
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, hlu, hnx] at h2
      cases h16 : (bpss16Macro[q]?.bind (fun r => r[s]?)).join with
      | none => simp [h16] at h2
      | some a16 =>
        simp only [h16] at h2
        rcases a16 with ⟨w16, r16, n16⟩
        cases n16 with
        | none => simp at h2
        | some q16' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          rcases h2 with ⟨⟨hw, hr⟩, hqeq⟩
          refine ⟨q16', ?_, hqeq⟩
          simp [hw, hr]
    simp only [step, projCfg16, hneg, ↓reduceIte, he] at hs15
    cases hr15 : bpss15Macro[q16To15 c16.q]? with
    | none => simp [hr15] at hs15
    | some row15 =>
      cases ha15 : row15[s]? with
      | none => simp [hr15, ha15] at hs15
      | some oact15 =>
        cases oact15 with
        | none => simp [hr15, ha15] at hs15
        | some a15 =>
          cases hnx : a15.next with
          | none => simp [hr15, ha15, hnx] at hs15
          | some q15' =>
            simp [hr15, ha15, hnx] at hs15
            subst c15'
            have hlu15 : (bpss15Macro[q16To15 c16.q]?.bind (fun r => r[s]?)).join = some a15 := by
              simp [hr15, ha15]
            have hc1 : c16.q = qP1CHK → s = sO := fun hq => by
              have := hsplit.1 hq; rw [he] at this; exact Option.some.inj this
            have hc2 : c16.q = qP1F1 → s = sDot ∨ s = sHash := fun hq => by
              rcases hsplit.2 hq with h | h <;> rw [he] at h
              · exact Or.inl (Option.some.inj h)
              · exact Or.inr (Option.some.inj h)
            obtain ⟨q16', hlu16, hqeq⟩ := hcases c16.q s hq16 hs hc1 hc2 a15 q15' hlu15 hnx
            cases hr16 : bpss16Macro[c16.q]? with
            | none => simp [hr16] at hlu16
            | some row16 =>
              cases ha16 : row16[s]? with
              | none => simp [hr16, ha16] at hlu16
              | some oact16 =>
                cases oact16 with
                | none => simp [hr16, ha16] at hlu16
                | some a16 =>
                  simp only [hr16, Option.bind_some, ha16, Option.join_some, Option.some.injEq] at hlu16
                  refine ⟨⟨q16', c16.h + (if a15.right then 1 else -1), c16.w.set c16.h.toNat a15.write⟩, ?_, ?_⟩
                  · simp [step, hneg, he, hr16, ha16, hlu16]
                  · simp [projCfg16, hqeq]

/-! ## Part 2: Exact Mirrored 2-Bit Block Encoding (`BB42_BHO_TNF`) & `Sigma >= #_count` Lemma -/

/-- Exact mirrored `och` 2-bit block encoding for canonical `1RB`-TNF `BB42_BHO_TNF`:
    `.` = `00`, `O` = `10` (mirror of `01`), `C` = `01` (mirror of `10`), `#` = `11`. -/
def encSymMir : Nat → W
  | 0 => [0, 0]  -- '.'
  | 1 => [1, 0]  -- 'O' (mirrored from 01)
  | 2 => [0, 1]  -- 'C' (mirrored from 10)
  | _ => [1, 1]  -- '#'

/-- Mirrored tape encoding: reverses the macro tape and encodes each cell with `encSymMir`.
    Equals `(w.flatMap encSymOrig).reverse`. -/
def encTapeMir (w : W) : W := w.reverse.flatMap encSymMir

/-- Mirrored configuration encoding into `BB42_BHO_TNF`: macro cell `c.h` sits at reversed block
    index `c.w.length - 1 - c.h`, with binary port `(port c.q).1` and entry side `(port c.q).2`. -/
def encCfgMir (port : Nat → Nat × Nat) (c : C) : C :=
  ⟨(port c.q).1, 2 * ((c.w.length : Int) - 1 - c.h) + ((port c.q).2 : Int), encTapeMir c.w⟩

theorem encSymMir_length (s : Nat) : (encSymMir s).length = 2 := by
  cases s with
  | zero => rfl
  | succ s =>
    cases s with
    | zero => rfl
    | succ s =>
      cases s with
      | zero => rfl
      | succ _ => rfl

theorem encTapeMir_append (u v : W) : encTapeMir (u ++ v) = encTapeMir v ++ encTapeMir u := by
  simp [encTapeMir, List.reverse_append, List.flatMap_append]

theorem encTapeMir_length (w : W) : (encTapeMir w).length = 2 * w.length := by
  have hlen : ∀ (l : W), (l.flatMap encSymMir).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, encSymMir_length, List.length_cons] at ih ⊢
      omega
  simpa [encTapeMir] using hlen w.reverse

theorem encCfgMir_frame (port : Nat → Nat × Nat) (pre post : W) (c : C) :
    encCfgMir port (frame pre post c) =
      frame (encTapeMir post) (encTapeMir pre) (encCfgMir port c) := by
  simp only [encCfgMir, frame, encTapeMir_append, encTapeMir_length, List.length_append,
             List.append_assoc, C.mk.injEq, true_and, and_true]
  omega

theorem countOnes_encSymMir_ge_two_hash (s : Nat) :
    countOnes (encSymMir s) ≥ (if s == sHash then 2 else 0) := by
  cases s with
  | zero => decide
  | succ s =>
    cases s with
    | zero => decide
    | succ s =>
      cases s with
      | zero => decide
      | succ s =>
        cases s with
        | zero => decide
        | succ _ => simp [encSymMir, countOnes, countSym, sHash]

/-- Every `#` macro block encodes to `[1, 1]` (containing TWO binary `1`s!), so the total number
    of binary `1`s in `encTapeMir w` is ALWAYS at least `2 * countSym sHash w`! -/
theorem countOnes_encTapeMir_ge_two_hash (w : W) :
    countOnes (encTapeMir w) ≥ 2 * countSym sHash w := by
  have haux : ∀ (l : W), countOnes (l.flatMap encSymMir) ≥ 2 * countSym sHash l := by
    intro l
    induction l with
    | nil => simp [countOnes, countSym]
    | cons x xs ih =>
      have hx := countOnes_encSymMir_ge_two_hash x
      have happ : countOnes (encSymMir x ++ xs.flatMap encSymMir) =
          countOnes (encSymMir x) + countOnes (xs.flatMap encSymMir) :=
        countSym_append 1 (encSymMir x) (xs.flatMap encSymMir)
      have hcons : countSym sHash (x :: xs) = (if x == sHash then 1 else 0) + countSym sHash xs := by
        simp only [countSym, List.countP_cons]
        split <;> omega
      change countOnes (encSymMir x ++ xs.flatMap encSymMir) ≥ 2 * countSym sHash (x :: xs)
      rw [happ, hcons]
      split at hx <;> simp_all <;> omega
  simpa [encTapeMir, countSym_reverse] using haux w.reverse

/-- Immediate corollary: `Sigma = countOnes (encTapeMir w) ≥ countSym sHash w`! -/
theorem countOnes_encTapeMir_ge_hash (w : W) :
    countOnes (encTapeMir w) ≥ countSym sHash w := by
  have h := countOnes_encTapeMir_ge_two_hash w
  omega

abbrev encSym : Nat → W := encSymMir
abbrev encTape : W → W := encTapeMir

theorem countOnes_encTape_ge_hash (w : W) :
    countOnes (encTape w) ≥ countSym sHash w :=
  countOnes_encTapeMir_ge_hash w

/-! ## Part 3: Generic 51-Window Mirrored Bisimulation & Slot-Avoiding Framed Halt Lifting -/

/-- `Simulates50Mir bm port`: `bm` simulates all 50 active non-halting transitions of `bpss16Macro`
    in mirrored `L <-> R` orientation. -/
def Simulates50Mir (bm : TM) (port : Nat → Nat × Nat) : Prop :=
  ∀ q s w' right q',
    (bpss16Macro[q]?.bind (fun row => row[s]?)).join = some ⟨w', right, some q'⟩ →
    ∃ k, Path bm k
      ⟨(port q).1, ((port q).2 : Int), encSymMir s⟩
      ⟨(port q').1, (if right then (-2 : Int) else (2 : Int)) + ((port q').2 : Int), encSymMir w'⟩

/-- `Simulates50AvoidingSlotMir bm okState okSlot port`: all 50 non-halting transitions stay strictly
    inside `okState` AND never execute forbidden slots (e.g. boot `{0..3}` and dead slot `E1 = (4, 1)`). -/
def Simulates50AvoidingSlotMir (bm : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool)
    (port : Nat → Nat × Nat) : Prop :=
  ∀ q s w' right q',
    (bpss16Macro[q]?.bind (fun row => row[s]?)).join = some ⟨w', right, some q'⟩ →
    ∃ k, PathAvoidingSlot bm okState okSlot k
      ⟨(port q).1, ((port q).2 : Int), encSymMir s⟩
      ⟨(port q').1, (if right then (-2 : Int) else (2 : Int)) + ((port q').2 : Int), encSymMir w'⟩

/-- `SimulatesHaltMir bm port`: the 51st active transition `(S1, .) -> Z` physically halts `haltLift bm`
    within the 2-bit `.` block, turning `[0, 0]` into `[1, 1]` (`#`, contributing 2 binary `1`s!) without
    touching any exterior block on the tape. -/
def SimulatesHaltMir (bm : TM) (port : Nat → Nat × Nat) : Prop :=
  ∃ k h' w',
    w'.length = 2 ∧
    countOnes w' ≥ 2 ∧
    Path (haltLift bm) k
      ⟨(port qS1).1, ((port qS1).2 : Int), encSymMir sDot⟩
      ⟨bm.length, h', w'⟩

/-- `SimulatesHaltAvoidingSlotMir bm okState okSlot port`: the 51st halting transition also avoids
    all forbidden states and slots. -/
def SimulatesHaltAvoidingSlotMir (bm : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool)
    (port : Nat → Nat × Nat) : Prop :=
  ∃ k h' w',
    w'.length = 2 ∧
    countOnes w' ≥ 2 ∧
    PathAvoidingSlot (haltLift bm) (fun q => okState q || q == bm.length) okSlot k
      ⟨(port qS1).1, ((port qS1).2 : Int), encSymMir sDot⟩
      ⟨bm.length, h', w'⟩

def Simulates51Mir (bm : TM) (port : Nat → Nat × Nat) : Prop :=
  Simulates50Mir bm port ∧ SimulatesHaltMir bm port

def Simulates51AvoidingSlotMir (bm : TM) (okState : Nat → Bool) (okSlot : Nat → Nat → Bool)
    (port : Nat → Nat × Nat) : Prop :=
  Simulates50AvoidingSlotMir bm okState okSlot port ∧
  SimulatesHaltAvoidingSlotMir bm okState okSlot port

theorem Simulates50AvoidingSlotMir.toSimulates50Mir {bm okState okSlot port}
    (h : Simulates50AvoidingSlotMir bm okState okSlot port) : Simulates50Mir bm port := by
  intro q s w' right q' hact
  obtain ⟨k, hp⟩ := h q s w' right q' hact
  exact ⟨k, hp.toPath⟩

theorem SimulatesHaltAvoidingSlotMir.toSimulatesHaltMir {bm okState okSlot port}
    (h : SimulatesHaltAvoidingSlotMir bm okState okSlot port) : SimulatesHaltMir bm port := by
  obtain ⟨k, h', w', hlen, hones, hp⟩ := h
  exact ⟨k, h', w', hlen, hones, hp.toPath⟩

theorem Simulates51AvoidingSlotMir.toSimulates51Mir {bm okState okSlot port}
    (h : Simulates51AvoidingSlotMir bm okState okSlot port) : Simulates51Mir bm port :=
  ⟨h.1.toSimulates50Mir, h.2.toSimulatesHaltMir⟩

private theorem list_split_at {α : Type} (w : List α) (i : Nat) (hi : i < w.length) :
    w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by
  induction w generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem list_set_split {α : Type} (w : List α) (i : Nat) (x : α) (hi : i < w.length) :
    w.set i x = w.take i ++ [x] ++ w.drop (i + 1) := by
  induction w generalizing i with
  | nil => cases hi
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

/-- Single-step mirrored bisimulation lifting on `bpss16Macro`. -/
theorem bpss_step_sim {bm : TM} {port : Nat → Nat × Nat} (hsim : Simulates50Mir bm port)
    {c c' : C} (hs : step bpss16Macro c = some c') :
    ∃ k, Path bm k (encCfgMir port c) (encCfgMir port c') := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    have hlt : c.h.toNat < c.w.length := (List.getElem?_eq_some_iff.mp he).choose
    have hget : c.w[c.h.toNat] = s := (List.getElem?_eq_some_iff.mp he).choose_spec
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : bpss16Macro[c.q]? with
    | none => simp [hr] at hs
    | some row =>
      cases ha : row[s]? with
      | none => simp [hr, ha] at hs
      | some oact =>
        cases oact with
        | none => simp [hr, ha] at hs
        | some act =>
          cases hnx : act.next with
          | none => simp [hr, ha, hnx] at hs
          | some q' =>
            simp [hr, ha, hnx] at hs
            subst c'
            cases act with
            | mk aw ar an =>
              simp only at hnx
              subst an
              have hact : (bpss16Macro[c.q]?.bind (fun r => r[s]?)).join =
                  some ⟨aw, ar, some q'⟩ := by
                simp [hr, ha]
              obtain ⟨k, hpath⟩ := hsim c.q s aw ar q' hact
              refine ⟨k, ?_⟩
              let preM := c.w.take c.h.toNat
              let postM := c.w.drop (c.h.toNat + 1)
              have hfr := framed hpath (encTapeMir postM) (encTapeMir preM)
              have hsplit0 : c.w = preM ++ [s] ++ postM := by
                rw [← hget]; exact list_split_at c.w c.h.toNat hlt
              have hsplit : encTapeMir c.w =
                  encTapeMir postM ++ (encSymMir s ++ encTapeMir preM) := by
                have h := congrArg encTapeMir hsplit0
                simpa [encTapeMir_append, encTapeMir, List.append_assoc] using h
              have hset : encTapeMir (c.w.set c.h.toNat aw) =
                  encTapeMir postM ++ (encSymMir aw ++ encTapeMir preM) := by
                rw [list_set_split c.w c.h.toNat aw hlt]
                simp [encTapeMir, List.append_assoc, preM, postM]
              have hlen_post : (encTapeMir postM).length = 2 * (c.w.length - (c.h.toNat + 1)) := by
                rw [encTapeMir_length, List.length_drop]
              have hpos1 : ((encTapeMir postM).length : Int) + ((port c.q).2 : Int) =
                  2 * ((c.w.length : Int) - 1 - c.h) + ((port c.q).2 : Int) := by
                rw [hlen_post]; omega
              have hpos2 : ((encTapeMir postM).length : Int) +
                  ((if ar then (-2 : Int) else 2) + ((port q').2 : Int)) =
                  2 * (((c.w.set c.h.toNat aw).length : Int) - 1 - (c.h + if ar then 1 else -1)) +
                    ((port q').2 : Int) := by
                rw [hlen_post, List.length_set]; cases ar <;> simp <;> omega
              simpa [encCfgMir, frame, hsplit, hset, hpos1, hpos2] using hfr

/-- Multi-step generic mirrored bisimulation lifting theorem `bpss_path_sim`. -/
theorem bpss_path_sim {bm : TM} {port : Nat → Nat × Nat} (hsim : Simulates50Mir bm port)
    {n : Nat} {c c' : C} (hp : Path bpss16Macro n c c') :
    ∃ k, Path bm k (encCfgMir port c) (encCfgMir port c') := by
  induction n generalizing c with
  | zero =>
    simp [Path, run] at hp
    subst c'
    exact ⟨0, rfl⟩
  | succ n ih =>
    cases hs : step bpss16Macro c with
    | none => simp [Path, run, hs] at hp
    | some v =>
      obtain ⟨k1, hk1⟩ := bpss_step_sim hsim hs
      obtain ⟨k2, hk2⟩ := ih (by simpa [Path, run, hs] using hp)
      exact ⟨k1 + k2, join hk1 hk2⟩

/-- Slot-avoiding single-step mirrored lifting theorem. -/
theorem bpss_step_sim_avoiding_slot {bm : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    {port : Nat → Nat × Nat} (hsim : Simulates50AvoidingSlotMir bm okState okSlot port)
    {c c' : C} (hs : step bpss16Macro c = some c') :
    ∃ k, PathAvoidingSlot bm okState okSlot k (encCfgMir port c) (encCfgMir port c') := by
  by_cases hneg : c.h < 0
  · simp [step, hneg] at hs
  cases he : c.w[c.h.toNat]? with
  | none => simp [step, hneg, he] at hs
  | some s =>
    have hlt : c.h.toNat < c.w.length := (List.getElem?_eq_some_iff.mp he).choose
    have hget : c.w[c.h.toNat] = s := (List.getElem?_eq_some_iff.mp he).choose_spec
    simp only [step, hneg, ↓reduceIte, he] at hs
    cases hr : bpss16Macro[c.q]? with
    | none => simp [hr] at hs
    | some row =>
      cases ha : row[s]? with
      | none => simp [hr, ha] at hs
      | some oact =>
        cases oact with
        | none => simp [hr, ha] at hs
        | some act =>
          cases hnx : act.next with
          | none => simp [hr, ha, hnx] at hs
          | some q' =>
            simp [hr, ha, hnx] at hs
            subst c'
            cases act with
            | mk aw ar an =>
              simp only at hnx
              subst an
              have hact : (bpss16Macro[c.q]?.bind (fun r => r[s]?)).join =
                  some ⟨aw, ar, some q'⟩ := by
                simp [hr, ha]
              obtain ⟨k, hpath⟩ := hsim c.q s aw ar q' hact
              refine ⟨k, ?_⟩
              let preM := c.w.take c.h.toNat
              let postM := c.w.drop (c.h.toNat + 1)
              have hfr := framedAvoidingSlot hpath (encTapeMir postM) (encTapeMir preM)
              have hsplit0 : c.w = preM ++ [s] ++ postM := by
                rw [← hget]; exact list_split_at c.w c.h.toNat hlt
              have hsplit : encTapeMir c.w =
                  encTapeMir postM ++ (encSymMir s ++ encTapeMir preM) := by
                have h := congrArg encTapeMir hsplit0
                simpa [encTapeMir_append, encTapeMir, List.append_assoc] using h
              have hset : encTapeMir (c.w.set c.h.toNat aw) =
                  encTapeMir postM ++ (encSymMir aw ++ encTapeMir preM) := by
                rw [list_set_split c.w c.h.toNat aw hlt]
                simp [encTapeMir, List.append_assoc, preM, postM]
              have hlen_post : (encTapeMir postM).length = 2 * (c.w.length - (c.h.toNat + 1)) := by
                rw [encTapeMir_length, List.length_drop]
              have hpos1 : ((encTapeMir postM).length : Int) + ((port c.q).2 : Int) =
                  2 * ((c.w.length : Int) - 1 - c.h) + ((port c.q).2 : Int) := by
                rw [hlen_post]; omega
              have hpos2 : ((encTapeMir postM).length : Int) +
                  ((if ar then (-2 : Int) else 2) + ((port q').2 : Int)) =
                  2 * (((c.w.set c.h.toNat aw).length : Int) - 1 - (c.h + if ar then 1 else -1)) +
                    ((port q').2 : Int) := by
                rw [hlen_post, List.length_set]; cases ar <;> simp <;> omega
              simpa [encCfgMir, frame, hsplit, hset, hpos1, hpos2] using hfr

/-- Slot-avoiding multi-step mirrored bisimulation lifting theorem `bpss_path_sim_avoiding_slot`. -/
theorem bpss_path_sim_avoiding_slot {bm : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    {port : Nat → Nat × Nat} (hsim : Simulates50AvoidingSlotMir bm okState okSlot port)
    {n : Nat} {c c' : C} (hok0 : okState (port c.q).1 = true) (hp : Path bpss16Macro n c c') :
    ∃ k, PathAvoidingSlot bm okState okSlot k (encCfgMir port c) (encCfgMir port c') := by
  induction n generalizing c with
  | zero =>
    simp [Path, run] at hp
    subst c'
    exact ⟨0, by simp [PathAvoidingSlot, runAvoidingSlot, encCfgMir, hok0]⟩
  | succ n ih =>
    cases hs : step bpss16Macro c with
    | none => simp [Path, run, hs] at hp
    | some v =>
      obtain ⟨k1, hk1⟩ := bpss_step_sim_avoiding_slot hsim hs
      have hokv : okState (port v.q).1 = true := hk1.end_ok
      obtain ⟨k2, hk2⟩ := ih hokv (by simpa [Path, run, hs] using hp)
      exact ⟨k1 + k2, joinAvoidingSlot hk1 hk2⟩

/-- Framed Halt Step Lifting (`S1:. -> Z`) with exact `Sigma >= 2 * (#_pre + 1) >= #_halted`. -/
theorem bpss_halt_step_sim_avoiding_slot {bm : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    {port : Nat → Nat × Nat} (hhalt : SimulatesHaltAvoidingSlotMir bm okState okSlot port)
    {c : C} (hq : c.q = qS1) (hnn : ¬ (c.h < 0)) (hread : c.w[c.h.toNat]? = some sDot) :
    ∃ k h_fin w_fin,
      PathAvoidingSlot (haltLift bm) (fun q => okState q || q == bm.length) okSlot k
        (encCfgMir port c) ⟨bm.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ 2 * (countSym sHash c.w + 1) := by
  obtain ⟨k, h', w', _, hw1, hp⟩ := hhalt
  have hlt : c.h.toNat < c.w.length := (List.getElem?_eq_some_iff.mp hread).choose
  have hget : c.w[c.h.toNat] = sDot := (List.getElem?_eq_some_iff.mp hread).choose_spec
  let preM := c.w.take c.h.toNat
  let postM := c.w.drop (c.h.toNat + 1)
  have hsplit0 : c.w = preM ++ [sDot] ++ postM := by
    rw [← hget]; exact list_split_at c.w c.h.toNat hlt
  have hfr := framedAvoidingSlot hp (encTapeMir postM) (encTapeMir preM)
  have hsplit : encTapeMir c.w = encTapeMir postM ++ (encSymMir sDot ++ encTapeMir preM) := by
    have h := congrArg encTapeMir hsplit0
    simpa [encTapeMir_append, encTapeMir, List.append_assoc] using h
  have hlen_post : (encTapeMir postM).length = 2 * (c.w.length - (c.h.toNat + 1)) := by
    rw [encTapeMir_length, List.length_drop]
  have hpos : ((encTapeMir postM).length : Int) + ((port qS1).2 : Int) =
      2 * ((c.w.length : Int) - 1 - c.h) + ((port c.q).2 : Int) := by
    rw [hq, hlen_post]; omega
  refine ⟨k, ((encTapeMir postM).length : Int) + h',
          encTapeMir postM ++ (w' ++ encTapeMir preM), ?_, ?_⟩
  · simpa [encCfgMir, frame, hq, hsplit, hpos] using hfr
  · have hc_orig : countSym sHash c.w = countSym sHash preM + countSym sHash postM := by
      rw [hsplit0]
      simp [countSym, sHash, sDot]
    have hc_fin : countOnes (encTapeMir postM ++ (w' ++ encTapeMir preM)) =
        countOnes (encTapeMir postM) + countOnes w' + countOnes (encTapeMir preM) := by
      simp [countOnes, countSym_append, Nat.add_assoc]
    have h1 := countOnes_encTapeMir_ge_two_hash preM
    have h2 := countOnes_encTapeMir_ge_two_hash postM
    omega

/-- Complete End-to-End Slot-Avoiding Halting Bisimulation Theorem:
    ANY multi-step `bpss16Macro` run reaching `S1:.` lifts to physical binary halting in `haltLift bm`,
    strictly avoiding boot states & forbidden slots, with final binary ones
    **`Sigma = countOnes w_fin ≥ 2 * (countSym sHash c_pre.w + 1)`** (hence `≥ #_count_halted ≥ #_count_pre`)! -/
theorem bpss_halt_path_sim_avoiding_slot {bm : TM} {okState : Nat → Bool} {okSlot : Nat → Nat → Bool}
    {port : Nat → Nat × Nat}
    (hwf : ValidTargets bm)
    (hsim : Simulates51AvoidingSlotMir bm okState okSlot port)
    {n : Nat} {c c_pre : C}
    (hok0 : okState (port c.q).1 = true)
    (hp : Path bpss16Macro n c c_pre)
    (hq : c_pre.q = qS1) (hnn : ¬ (c_pre.h < 0)) (hread : c_pre.w[c_pre.h.toNat]? = some sDot) :
    ∃ k h_fin w_fin,
      PathAvoidingSlot (haltLift bm) (fun q => okState q || q == bm.length) okSlot k
        (encCfgMir port c) ⟨bm.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ 2 * (countSym sHash c_pre.w + 1) := by
  obtain ⟨k1, hp1⟩ := bpss_path_sim_avoiding_slot hsim.1 hok0 hp
  have hp1' := pathAvoidingSlot_to_haltLift hwf hp1
  obtain ⟨k2, h_fin, w_fin, hp2, hones⟩ := bpss_halt_step_sim_avoiding_slot hsim.2 hq hnn hread
  exact ⟨k1 + k2, h_fin, w_fin, joinAvoidingSlot hp1' hp2, hones⟩

/-- Plain framed halting bisimulation theorem `bpss_halt_path_sim` (`Sigma >= #_count`). -/
theorem bpss_halt_path_sim {bm : TM} {port : Nat → Nat × Nat}
    (hwf : ValidTargets bm)
    (hsim : Simulates51Mir bm port)
    {n : Nat} {c c_pre : C}
    (hp : Path bpss16Macro n c c_pre)
    (hq : c_pre.q = qS1) (hnn : ¬ (c_pre.h < 0)) (hread : c_pre.w[c_pre.h.toNat]? = some sDot) :
    ∃ k h_fin w_fin,
      Path (haltLift bm) k (encCfgMir port c) ⟨bm.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ countSym sHash c_pre.w + 1 := by
  obtain ⟨k1, hp1⟩ := bpss_path_sim hsim.1 hp
  have hp1' := path_to_haltLift hwf hp1
  obtain ⟨k2, h', w', _, hw1, hp2⟩ := hsim.2
  have hlt : c_pre.h.toNat < c_pre.w.length := (List.getElem?_eq_some_iff.mp hread).choose
  have hget : c_pre.w[c_pre.h.toNat] = sDot := (List.getElem?_eq_some_iff.mp hread).choose_spec
  let preM := c_pre.w.take c_pre.h.toNat
  let postM := c_pre.w.drop (c_pre.h.toNat + 1)
  have hsplit0 : c_pre.w = preM ++ [sDot] ++ postM := by
    rw [← hget]; exact list_split_at c_pre.w c_pre.h.toNat hlt
  have hfr := framed hp2 (encTapeMir postM) (encTapeMir preM)
  have hsplit : encTapeMir c_pre.w = encTapeMir postM ++ (encSymMir sDot ++ encTapeMir preM) := by
    have h := congrArg encTapeMir hsplit0
    simpa [encTapeMir_append, encTapeMir, List.append_assoc] using h
  have hlen_post : (encTapeMir postM).length = 2 * (c_pre.w.length - (c_pre.h.toNat + 1)) := by
    rw [encTapeMir_length, List.length_drop]
  have hpos : ((encTapeMir postM).length : Int) + ((port qS1).2 : Int) =
      2 * ((c_pre.w.length : Int) - 1 - c_pre.h) + ((port c_pre.q).2 : Int) := by
    rw [hq, hlen_post]; omega
  have hp2' : Path (haltLift bm) k2 (encCfgMir port c_pre)
      ⟨bm.length, ((encTapeMir postM).length : Int) + h',
       encTapeMir postM ++ (w' ++ encTapeMir preM)⟩ := by
    simpa [encCfgMir, frame, hq, hsplit, hpos] using hfr
  refine ⟨k1 + k2, ((encTapeMir postM).length : Int) + h',
          encTapeMir postM ++ (w' ++ encTapeMir preM), join hp1' hp2', ?_⟩
  have hc_orig : countSym sHash c_pre.w = countSym sHash preM + countSym sHash postM := by
    rw [hsplit0]; simp [countSym, sHash, sDot]
  have hc_fin : countOnes (encTapeMir postM ++ (w' ++ encTapeMir preM)) =
      countOnes (encTapeMir postM) + countOnes w' + countOnes (encTapeMir preM) := by
    simp [countOnes, countSym_append, Nat.add_assoc]
  have h1 := countOnes_encTapeMir_ge_hash preM
  have h2 := countOnes_encTapeMir_ge_hash postM
  omega

/-! ## Part 4: Fast O(1) Zipper Evaluator for `bpss16Macro` & Kernel-Checked Milestones -/

inductive Q16
  | S0 | S1 | M | CHK | F0 | F1 | B | P0 | P1CHK | P1F1 | F0S | KC | G | P | FCP | R
  deriving DecidableEq, Repr

inductive Sym4
  | dot | O | C | hash
  deriving DecidableEq, Repr

def Q16.toNat : Q16 → Nat
  | .S0 => 0  | .S1 => 1  | .M => 2   | .CHK => 3
  | .F0 => 4  | .F1 => 5  | .B => 6   | .P0 => 7
  | .P1CHK => 8 | .P1F1 => 9 | .F0S => 10 | .KC => 11
  | .G => 12  | .P => 13  | .FCP => 14 | .R => 15

def Sym4.toNat : Sym4 → Nat
  | .dot => 0 | .O => 1 | .C => 2 | .hash => 3

/-- O(1) pattern-matched transition function for all 50 non-halting transitions of `bpss16Macro`. -/
def bpss16Delta : Q16 → Sym4 → Option (ZipAct Q16 Sym4)
  | .S0,    .dot  => some ⟨.C,    false, .R⟩
  | .S0,    .O    => some ⟨.dot,  false, .S1⟩
  | .S0,    .C    => some ⟨.hash, false, .S0⟩
  | .S0,    .hash => some ⟨.dot,  false, .S1⟩
  | .S1,    .dot  => none
  | .S1,    .O    => some ⟨.dot,  false, .M⟩
  | .S1,    .C    => some ⟨.hash, false, .M⟩
  | .S1,    .hash => some ⟨.dot,  false, .M⟩
  | .M,     .dot  => some ⟨.dot,  true,  .P⟩
  | .M,     .O    => some ⟨.O,    false, .CHK⟩
  | .M,     .C    => some ⟨.hash, false, .M⟩
  | .M,     .hash => some ⟨.O,    false, .CHK⟩
  | .CHK,   .dot  => some ⟨.dot,  true,  .P0⟩
  | .CHK,   .O    => some ⟨.hash, true,  .P1CHK⟩
  | .CHK,   .C    => some ⟨.C,    true,  .P0⟩
  | .CHK,   .hash => some ⟨.hash, true,  .P1CHK⟩
  | .F0,    .dot  => some ⟨.O,    true,  .P0⟩
  | .F0,    .O    => some ⟨.O,    true,  .F0⟩
  | .F0,    .C    => some ⟨.C,    true,  .F0⟩
  | .F0,    .hash => some ⟨.C,    false, .B⟩
  | .F1,    .dot  => some ⟨.dot,  true,  .P1F1⟩
  | .F1,    .O    => some ⟨.O,    true,  .F1⟩
  | .F1,    .C    => some ⟨.C,    true,  .F1⟩
  | .F1,    .hash => some ⟨.C,    false, .B⟩
  | .B,     .dot  => some ⟨.dot,  false, .B⟩
  | .B,     .O    => some ⟨.O,    false, .B⟩
  | .B,     .C    => some ⟨.C,    false, .B⟩
  | .B,     .hash => some ⟨.O,    false, .M⟩
  | .P0,    .dot  => some ⟨.hash, false, .R⟩
  | .P0,    .O    => some ⟨.hash, true,  .F0S⟩
  | .P0,    .C    => none
  | .P0,    .hash => some ⟨.O,    false, .KC⟩
  | .P1CHK, .dot  => none
  | .P1CHK, .O    => some ⟨.O,    true,  .G⟩
  | .P1CHK, .C    => none
  | .P1CHK, .hash => none
  | .P1F1,  .dot  => some ⟨.dot,  false, .B⟩
  | .P1F1,  .O    => none
  | .P1F1,  .C    => none
  | .P1F1,  .hash => some ⟨.O,    false, .S0⟩
  | .F0S,   .dot  => none
  | .F0S,   .O    => none
  | .F0S,   .C    => none
  | .F0S,   .hash => some ⟨.C,    true,  .F0⟩
  | .KC,    .dot  => none
  | .KC,    .O    => some ⟨.C,    false, .R⟩
  | .KC,    .C    => none
  | .KC,    .hash => none
  | .G,     .dot  => none
  | .G,     .O    => some ⟨.hash, true,  .P⟩
  | .G,     .C    => some ⟨.dot,  true,  .FCP⟩
  | .G,     .hash => some ⟨.C,    true,  .F1⟩
  | .P,     .dot  => some ⟨.hash, false, .S0⟩
  | .P,     .O    => some ⟨.O,    true,  .P⟩
  | .P,     .C    => some ⟨.C,    true,  .P⟩
  | .P,     .hash => some ⟨.O,    false, .R⟩
  | .FCP,   .dot  => some ⟨.C,    false, .R⟩
  | .FCP,   .O    => some ⟨.O,    true,  .FCP⟩
  | .FCP,   .C    => some ⟨.C,    true,  .FCP⟩
  | .FCP,   .hash => some ⟨.C,    false, .R⟩
  | .R,     .dot  => some ⟨.C,    true,  .G⟩
  | .R,     .O    => some ⟨.O,    false, .R⟩
  | .R,     .C    => some ⟨.C,    false, .R⟩
  | .R,     .hash => some ⟨.O,    true,  .G⟩

theorem bpss16Delta_sound : DeltaZSound bpss16Macro Q16.toNat Sym4.toNat bpss16Delta := by
  intro q s a h
  cases q <;> cases s <;> simp [bpss16Delta] at h <;> subst a <;> rfl

private def natToSym4 : Nat → Sym4
  | 0 => .dot | 1 => .O | 2 => .C | _ => .hash

/-! ### Exact Macro Word Definitions for `BB(42)` Turn 0, Turn 1, and Turn 36 (`fuel = 7` / canonical `fuel = 10`) -/

/-- Exact Turn 0 macro word (`20` cells, head at `18` in `S0`):
    `'OC#OC#OC#OC#OC#OCO##'` = `[(0,0),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1)]` (`([[[[[[`) + `#` (`fuel = 1`). -/
def turn0Word : W :=
  [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1, 3, 3]

/-- Exact Turn 1 macro word (`22` cells, head at `20` in `S0`, `mstep = 245`):
    `'.OCO#COOCOOCOOCOOCOCO#'` = `[(0,0),(1,1),(2,1),(3,1),(4,1),(5,1),(6,0),(7,0)]` (`([[[[[((`) + `#`. -/
def turn1Word : W :=
  [0, 1, 2, 1, 3, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 3]

/-- Exact Turn 36 macro word (`94` cells, head at `86` in `S0`, `mstep = 11,371`):
    100% `#`-free left word (`86` cells, prefix `([[[[[` completely untouched, `> psi_0(Omega_1^^4) >> LVO`)
    + `#######` (`fuel = 7`)! -/
def turn36Word : W :=
  [0, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1,
   2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1,
   2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]

/-- Exact canonical unpadded Turn 36 word (`94` cells, head at `83` in `S0`, `mstep = 11,374`):
    `.` + exact canonical run-length encoding (`O^{b+1}C^{u+1}`) of the 27-node Pair Sequence (`([[[[[())(())()())...(())()(`)
    with ZERO `#`s and ZERO trailing `C`s + `##########` (`fuel = 10`)! -/
def turn36CanonicalWord : W :=
  [0, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1,
   2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1,
   2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

private def turn0Pad1Z : ZipCfg Q16 Sym4 :=
  ⟨.S0, ([0] ++ turn0Word.take 18).reverse.map natToSym4, .hash, [.hash, .dot]⟩

private def turn1Z : ZipCfg Q16 Sym4 :=
  ⟨.S0, (turn1Word.take 20).reverse.map natToSym4, .O, [.hash]⟩

private theorem bpss_turn0_to_turn1_z :
    runZPowers bpss16Delta [7, 6, 5, 4, 2, 0] turn0Pad1Z = some turn1Z := rfl

/-- Exact `245`-macro-step framed execution from Turn 0 (`([[[[[[`) to Turn 1 (`([[[[[((`). -/
theorem bpss_turn0_to_turn1 (pre post : W) :
    Path bpss16Macro 245
      (frame pre post ⟨qS0, 19, [0] ++ turn0Word ++ [0]⟩)
      (frame pre post ⟨qS0, 20, turn1Word⟩) := by
  have h := runZPowers_sound bpss16Delta_sound [7, 6, 5, 4, 2, 0] bpss_turn0_to_turn1_z
  have hsum : sumPowers [7, 6, 5, 4, 2, 0] = 245 := rfl
  have hstart : turn0Pad1Z.toC Q16.toNat Sym4.toNat = ⟨qS0, 19, [0] ++ turn0Word ++ [0]⟩ := rfl
  have hend : turn1Z.toC Q16.toNat Sym4.toNat = ⟨qS0, 20, turn1Word⟩ := rfl
  rw [hsum, hstart, hend] at h
  exact framed h pre post

private def turn0Pad36Z : ZipCfg Q16 Sym4 :=
  ⟨.S0,
   ([0] ++ turn0Word.take 18).reverse.map natToSym4,
   .hash,
   ([3] ++ List.replicate 73 0).map natToSym4⟩

private def turn36Z : ZipCfg Q16 Sym4 :=
  ⟨.S0,
   (turn36Word.take 86).reverse.map natToSym4,
   .C,
   (turn36Word.drop 87).map natToSym4⟩

private theorem bpss_turn0_to_turn36_z :
    runZPowers bpss16Delta [13, 11, 10, 6, 5, 3, 1, 0] turn0Pad36Z = some turn36Z := rfl

/-- Exact `11,371`-macro-step framed execution from Turn 0 (`([[[[[[`, `fuel = 1`) to Turn 36
    (`fuel = 7`, `#`-free 86-cell left word with untouched `([[[[[` prefix `> psi_0(Omega_1^^4)`). -/
theorem bpss_turn0_to_turn36_fuel7 (pre post : W) :
    Path bpss16Macro 11371
      (frame pre post ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩)
      (frame pre post ⟨qS0, 86, turn36Word⟩) := by
  have h := runZPowers_sound bpss16Delta_sound [13, 11, 10, 6, 5, 3, 1, 0] bpss_turn0_to_turn36_z
  have hsum : sumPowers [13, 11, 10, 6, 5, 3, 1, 0] = 11371 := rfl
  have hstart : turn0Pad36Z.toC Q16.toNat Sym4.toNat =
      ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩ := rfl
  have hend : turn36Z.toC Q16.toNat Sym4.toNat = ⟨qS0, 86, turn36Word⟩ := rfl
  rw [hsum, hstart, hend] at h
  exact framed h pre post

/-- Exact `11,374`-macro-step framed execution from Turn 0 to Turn 36 canonical unpadded state
    (`S0@83`, exact `#`-free `encode_b01_rl` with ZERO trailing `C`s and **`fuel = 10`** `#`s!). -/
theorem bpss_turn0_to_turn36_canonical (pre post : W) :
    Path bpss16Macro 11374
      (frame pre post ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩)
      (frame pre post ⟨qS0, 83, turn36CanonicalWord⟩) := by
  have h1 := bpss_turn0_to_turn36_fuel7 [] []
  have h2 : Path bpss16Macro 3 ⟨qS0, 86, turn36Word⟩ ⟨qS0, 83, turn36CanonicalWord⟩ := by decide
  have h := join (by simpa [frame] using h1) h2
  exact framed h pre post

/-! ### Exact Pre-Halting Witnesses on `bpss16Macro`: `1`, `omega`, `omega^omega`, and `eps_0` -/

/-- `1 = [(0,0)]` (`O#`, `n0 = 1`) reaches pre-halt `S1:.` in `1` macro step with `#_pre = 1`
    (halted `# = 2`, `Sigma ≥ 4`). -/
theorem bpss_prehalt_one (pre post : W) :
    Path bpss16Macro 1
      (frame pre post ⟨qS0, 1, [0, 1, 3]⟩)
      (frame pre post ⟨qS1, 0, [0, 0, 3]⟩) :=
  framed (by decide) pre post

private def omegaStartZ : ZipCfg Q16 Sym4 :=
  ⟨.S0, [.C, .O, .dot], .O, [.hash, .dot, .dot, .dot]⟩

private def omegaEndZ : ZipCfg Q16 Sym4 :=
  ⟨.S1, [], .dot, [.dot, .hash, .hash, .hash, .hash, .hash, .hash]⟩

private theorem bpss_prehalt_omega_z :
    runZPowers bpss16Delta [5, 4, 0] omegaStartZ = some omegaEndZ := rfl

/-- `w = [(0,0),(1,0)]` (`OCO#`, `n0 = 1`) reaches pre-halt `S1:.` in `49` macro steps with `#_pre = 6`
    (halted `# = 7`, `Sigma ≥ 14`). -/
theorem bpss_prehalt_omega (pre post : W) :
    Path bpss16Macro 49
      (frame pre post ⟨qS0, 3, [0, 1, 2, 1, 3, 0, 0, 0]⟩)
      (frame pre post ⟨qS1, 0, [0, 0, 3, 3, 3, 3, 3, 3]⟩) := by
  have h := runZPowers_sound bpss16Delta_sound [5, 4, 0] bpss_prehalt_omega_z
  have hsum : sumPowers [5, 4, 0] = 49 := rfl
  have hstart : omegaStartZ.toC Q16.toNat Sym4.toNat = ⟨qS0, 3, [0, 1, 2, 1, 3, 0, 0, 0]⟩ := rfl
  have hend : omegaEndZ.toC Q16.toNat Sym4.toNat = ⟨qS1, 0, [0, 0, 3, 3, 3, 3, 3, 3]⟩ := rfl
  rw [hsum, hstart, hend] at h
  exact framed h pre post

private def omegaOmegaStartZ : ZipCfg Q16 Sym4 :=
  ⟨.S0, [.C, .O, .C, .O, .dot], .O, [.hash] ++ List.replicate 13 .dot⟩

private def omegaOmegaEndZ : ZipCfg Q16 Sym4 :=
  ⟨.S1, [], .dot, [.dot] ++ List.replicate 18 .hash⟩

private theorem bpss_prehalt_omega_omega_z :
    runZPowers bpss16Delta [9, 7, 2, 1, 0] omegaOmegaStartZ = some omegaOmegaEndZ := rfl

/-- `omega^omega = [(0,0),(1,0),(2,0)]` (`(((` = `OCOCO#`, `n0 = 1`) reaches pre-halt `S1:.` in `647` macro steps
    with `#_pre = 18` (halted `# = 19`, `Sigma ≥ 38`). -/
theorem bpss_prehalt_omega_omega (pre post : W) :
    Path bpss16Macro 647
      (frame pre post ⟨qS0, 5, [0, 1, 2, 1, 2, 1, 3] ++ List.replicate 13 0⟩)
      (frame pre post ⟨qS1, 0, [0, 0] ++ List.replicate 18 3⟩) := by
  have h := runZPowers_sound bpss16Delta_sound [9, 7, 2, 1, 0] bpss_prehalt_omega_omega_z
  have hsum : sumPowers [9, 7, 2, 1, 0] = 647 := rfl
  have hstart : omegaOmegaStartZ.toC Q16.toNat Sym4.toNat =
      ⟨qS0, 5, [0, 1, 2, 1, 2, 1, 3] ++ List.replicate 13 0⟩ := rfl
  have hend : omegaOmegaEndZ.toC Q16.toNat Sym4.toNat =
      ⟨qS1, 0, [0, 0] ++ List.replicate 18 3⟩ := rfl
  rw [hsum, hstart, hend] at h
  exact framed h pre post

private def eps0StartZ : ZipCfg Q16 Sym4 :=
  ⟨.S0, [.O, .C, .O, .dot], .O, [.hash] ++ List.replicate 14 .dot⟩

private def eps0EndZ : ZipCfg Q16 Sym4 :=
  ⟨.S1, [], .dot, [.dot] ++ List.replicate 18 .hash⟩

private theorem bpss_prehalt_eps0_z :
    runZPowers bpss16Delta [9, 7, 5, 2, 1] eps0StartZ = some eps0EndZ := rfl

/-- `eps_0 = [(0,0),(1,1)]` (`OCOO#`, `n0 = 1`) reaches pre-halt `S1:.` in `678` macro steps
    with `#_pre = 18` (halted `# = 19`, `Sigma ≥ 38`). -/
theorem bpss_prehalt_eps0 (pre post : W) :
    Path bpss16Macro 678
      (frame pre post ⟨qS0, 4, [0, 1, 2, 1, 1, 3] ++ List.replicate 14 0⟩)
      (frame pre post ⟨qS1, 0, [0, 0] ++ List.replicate 18 3⟩) := by
  have h := runZPowers_sound bpss16Delta_sound [9, 7, 5, 2, 1] bpss_prehalt_eps0_z
  have hsum : sumPowers [9, 7, 5, 2, 1] = 678 := rfl
  have hstart : eps0StartZ.toC Q16.toNat Sym4.toNat =
      ⟨qS0, 4, [0, 1, 2, 1, 1, 3] ++ List.replicate 14 0⟩ := rfl
  have hend : eps0EndZ.toC Q16.toNat Sym4.toNat =
      ⟨qS1, 0, [0, 0] ++ List.replicate 18 3⟩ := rfl
  rw [hsum, hstart, hend] at h
  exact framed h pre post

end BPSSMacro

open BPSSMacro

namespace BB42_Proofs

set_option maxRecDepth 64000

/-! ## Part 1: Binary TM Well-Formedness, Mirrored Graph Isomorphism, and `Q42` Zipper Primitives -/

def countHalts (m : TM) : Nat :=
  (m.flatMap (fun row => row.filter (fun o => match o with | some a => a.next.isNone | none => false))).length

def wellFormedBinaryTM (m : TM) : Bool :=
  m.all (fun row => row.length == 2 && row.all (fun o => match o with
    | none => false
    | some a => (a.write == 0 || a.write == 1) && match a.next with
      | none => true
      | some q => q < m.length))

theorem validTargets_of_wellFormed {m : TM} (h : wellFormedBinaryTM m = true) : ValidTargets m := by
  intro q row s a q' hr ha hnx
  have hrow_mem : row ∈ m := List.mem_of_getElem? hr
  have hrow := List.all_eq_true.mp h row hrow_mem
  have hrow_slots := (Bool.and_eq_true _ _).mp hrow |>.2
  have hslot_mem : (some a) ∈ row := List.mem_of_getElem? ha
  have hslot := List.all_eq_true.mp hrow_slots (some a) hslot_mem
  have hnxt := (Bool.and_eq_true _ _).mp hslot |>.2
  simpa [hnx] using hnxt

/-- Check bijective mirrored (`L <-> R`) graph isomorphism between two 42-state binary TMs `orig` and `tnf`. -/
def checkMirroredIso (orig tnf : TM) (f finv : Nat → Nat) : Bool :=
  orig.length == tnf.length &&
  (List.range orig.length).all (fun u =>
    let v := f u
    decide (v < tnf.length) && finv v == u) &&
  (List.range tnf.length).all (fun v =>
    let u := finv v
    decide (u < orig.length) && f u == v) &&
  (List.range orig.length).all (fun u =>
    match orig[u]?, tnf[f u]? with
    | some r1, some r2 =>
      (List.range 2).all (fun s =>
        match r1[s]?, r2[s]? with
        | some (some a1), some (some a2) =>
          a1.write == a2.write && (!a1.right) == a2.right &&
          match a1.next, a2.next with
          | none, none => true
          | some q1, some q2 => f q1 == q2
          | _, _ => false
        | _, _ => false)
    | _, _ => false)

/-- Check bijective mirrored (`L <-> R`) embedding of `core` (on all defined slots; `none` slots
    such as the unused core slot `(19, 1)` are filled in `full`) into `full` via `f` and inverse `finv`. -/
def checkMirroredEmbedding (core full : TM) (f : Nat → Nat) (finv : Nat → Option Nat)
    (isBoot : Nat → Bool) : Bool :=
  (List.range core.length).all (fun u =>
    let v := f u
    decide (v < full.length) && !isBoot v && finv v == some u) &&
  (List.range full.length).all (fun v =>
    match finv v with
    | none => isBoot v
    | some u => decide (u < core.length) && f u == v && !isBoot v) &&
  (List.range core.length).all (fun u =>
    match core[u]?, full[f u]? with
    | some r1, some r2 =>
      (List.range 2).all (fun s =>
        match r1[s]?, r2[s]? with
        | some none, some (some _) => true  -- unused core slot (19, 1) reused for boot in full TM
        | some (some a1), some (some a2) =>
          a1.write == a2.write && (!a1.right) == a2.right &&
          match a1.next, a2.next with
          | none, none => true
          | some q1, some q2 => f q1 == q2
          | _, _ => false
        | _, _ => false)
    | _, _ => false)

/-- 42-state flat inductive enum for O(1) kernel reduction inside `MacroReturn.ZipCfg`. -/
inductive Q42
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28 | q29 | q30 | q31 | q32 | q33 | q34 | q35 | q36 | q37 | q38 | q39 | q40 | q41
  deriving DecidableEq, Repr

def Q42.toNat : Q42 → Nat
  | .q0 => 0
  | .q1 => 1
  | .q2 => 2
  | .q3 => 3
  | .q4 => 4
  | .q5 => 5
  | .q6 => 6
  | .q7 => 7
  | .q8 => 8
  | .q9 => 9
  | .q10 => 10
  | .q11 => 11
  | .q12 => 12
  | .q13 => 13
  | .q14 => 14
  | .q15 => 15
  | .q16 => 16
  | .q17 => 17
  | .q18 => 18
  | .q19 => 19
  | .q20 => 20
  | .q21 => 21
  | .q22 => 22
  | .q23 => 23
  | .q24 => 24
  | .q25 => 25
  | .q26 => 26
  | .q27 => 27
  | .q28 => 28
  | .q29 => 29
  | .q30 => 30
  | .q31 => 31
  | .q32 => 32
  | .q33 => 33
  | .q34 => 34
  | .q35 => 35
  | .q36 => 36
  | .q37 => 37
  | .q38 => 38
  | .q39 => 39
  | .q40 => 40
  | .q41 => 41

def boolToNat : Bool → Nat
  | false => 0
  | true  => 1

def natToBool : Nat → Bool
  | 0 => false
  | _ => true

/-! ## Part 2: Exact Tables (`bb42_orig`, `bpss38_core`, and Canonical `1RB`-TNF `bb42`) -/

/-- Unmirrored (`A0 = 1LB`) 42-state representation of the machine prior to `1RB`-TNF normalization. -/
def bb42_orig : TM := [
  [some ⟨1, false, some 1⟩, some ⟨1, false, some 0⟩],
  [some ⟨0, true, some 2⟩, some ⟨1, true, some 1⟩],
  [some ⟨1, false, some 3⟩, some ⟨1, true, some 3⟩],
  [some ⟨1, true, some 0⟩, some ⟨1, true, some 23⟩],
  [some ⟨0, true, some 32⟩, some ⟨1, true, some 27⟩],
  [some ⟨0, true, some 34⟩, some ⟨1, true, some 31⟩],
  [some ⟨0, true, some 36⟩, some ⟨1, true, some 30⟩],
  [some ⟨1, true, some 26⟩, some ⟨0, true, some 30⟩],
  [some ⟨1, true, some 33⟩, some ⟨1, true, some 33⟩],
  [some ⟨1, true, some 38⟩, some ⟨0, false, some 25⟩],
  [some ⟨1, true, some 37⟩, some ⟨1, false, some 39⟩],
  [some ⟨0, false, some 39⟩, some ⟨0, true, some 35⟩],
  [some ⟨1, true, some 30⟩, some ⟨1, false, some 40⟩],
  [some ⟨0, false, some 24⟩, some ⟨1, false, some 24⟩],
  [some ⟨0, false, some 24⟩, some ⟨0, false, some 38⟩],
  [some ⟨0, true, some 28⟩, some ⟨1, true, some 41⟩],
  [some ⟨0, false, some 41⟩, some ⟨0, false, some 41⟩],
  [some ⟨1, true, none⟩, some ⟨1, false, some 38⟩],
  [some ⟨0, false, some 38⟩, some ⟨0, false, some 38⟩],
  [some ⟨0, true, some 24⟩, some ⟨0, false, some 40⟩],
  [some ⟨1, true, some 31⟩, some ⟨1, false, some 39⟩],
  [some ⟨0, true, some 26⟩, some ⟨1, true, some 28⟩],
  [some ⟨1, true, some 29⟩, some ⟨0, false, some 37⟩],
  [some ⟨0, true, some 35⟩, some ⟨0, true, some 2⟩],
  [some ⟨0, false, some 13⟩, some ⟨1, false, some 14⟩],
  [some ⟨0, true, some 22⟩, some ⟨0, false, some 8⟩],
  [some ⟨1, false, some 10⟩, some ⟨1, true, some 21⟩],
  [some ⟨0, true, some 4⟩, some ⟨0, false, some 13⟩],
  [some ⟨0, true, some 21⟩, some ⟨0, false, some 11⟩],
  [some ⟨1, false, some 20⟩, some ⟨1, true, some 8⟩],
  [some ⟨0, true, some 6⟩, some ⟨0, false, some 20⟩],
  [some ⟨0, true, some 5⟩, some ⟨0, false, some 13⟩],
  [some ⟨1, true, some 22⟩, some ⟨1, true, some 4⟩],
  [some ⟨1, true, some 23⟩, some ⟨0, true, some 4⟩],
  [some ⟨0, true, some 19⟩, some ⟨1, true, some 5⟩],
  [some ⟨1, false, some 11⟩, some ⟨1, true, some 7⟩],
  [some ⟨1, false, some 12⟩, some ⟨1, true, some 6⟩],
  [some ⟨0, true, some 7⟩, some ⟨1, false, some 12⟩],
  [some ⟨0, false, some 15⟩, some ⟨1, false, some 9⟩],
  [some ⟨0, false, some 10⟩, some ⟨1, false, some 11⟩],
  [some ⟨1, false, some 12⟩, some ⟨0, false, some 16⟩],
  [some ⟨1, false, some 17⟩, some ⟨0, false, some 18⟩]
]

/-- Underlying 38-state binary core table (75 defined slots + single unused slot `(19, 1) = none`). -/
def bpss38_core : TM := [
  [some ⟨0, true, some 28⟩, some ⟨1, true, some 23⟩],
  [some ⟨0, true, some 30⟩, some ⟨1, true, some 27⟩],
  [some ⟨0, true, some 32⟩, some ⟨1, true, some 26⟩],
  [some ⟨1, true, some 22⟩, some ⟨0, true, some 26⟩],
  [some ⟨1, true, some 29⟩, some ⟨1, true, some 29⟩],
  [some ⟨1, true, some 34⟩, some ⟨0, false, some 21⟩],
  [some ⟨1, true, some 33⟩, some ⟨1, false, some 35⟩],
  [some ⟨0, false, some 35⟩, some ⟨0, true, some 31⟩],
  [some ⟨1, true, some 26⟩, some ⟨1, false, some 36⟩],
  [some ⟨0, false, some 20⟩, some ⟨1, false, some 20⟩],
  [some ⟨0, false, some 20⟩, some ⟨0, false, some 34⟩],
  [some ⟨0, true, some 24⟩, some ⟨1, true, some 37⟩],
  [some ⟨0, false, some 37⟩, some ⟨0, false, some 37⟩],
  [some ⟨1, true, none⟩, some ⟨1, false, some 34⟩],
  [some ⟨0, false, some 34⟩, some ⟨0, false, some 34⟩],
  [some ⟨0, true, some 20⟩, some ⟨0, false, some 36⟩],
  [some ⟨1, true, some 27⟩, some ⟨1, false, some 35⟩],
  [some ⟨0, true, some 22⟩, some ⟨1, true, some 24⟩],
  [some ⟨1, true, some 25⟩, some ⟨0, false, some 33⟩],
  [some ⟨0, true, some 31⟩, none],
  [some ⟨0, false, some 9⟩, some ⟨1, false, some 10⟩],
  [some ⟨0, true, some 18⟩, some ⟨0, false, some 4⟩],
  [some ⟨1, false, some 6⟩, some ⟨1, true, some 17⟩],
  [some ⟨0, true, some 0⟩, some ⟨0, false, some 9⟩],
  [some ⟨0, true, some 17⟩, some ⟨0, false, some 7⟩],
  [some ⟨1, false, some 16⟩, some ⟨1, true, some 4⟩],
  [some ⟨0, true, some 2⟩, some ⟨0, false, some 16⟩],
  [some ⟨0, true, some 1⟩, some ⟨0, false, some 9⟩],
  [some ⟨1, true, some 18⟩, some ⟨1, true, some 0⟩],
  [some ⟨1, true, some 19⟩, some ⟨0, true, some 0⟩],
  [some ⟨0, true, some 15⟩, some ⟨1, true, some 1⟩],
  [some ⟨1, false, some 7⟩, some ⟨1, true, some 3⟩],
  [some ⟨1, false, some 8⟩, some ⟨1, true, some 2⟩],
  [some ⟨0, true, some 3⟩, some ⟨1, false, some 8⟩],
  [some ⟨0, false, some 11⟩, some ⟨1, false, some 5⟩],
  [some ⟨0, false, some 6⟩, some ⟨1, false, some 7⟩],
  [some ⟨1, false, some 8⟩, some ⟨0, false, some 12⟩],
  [some ⟨1, false, some 13⟩, some ⟨0, false, some 14⟩]
]

/-- Exact canonical mirrored `1RB`-TNF 42-state binary TM **`BB42_BHO_TNF`**:
    `A0 = 1RB`, unique halt `U0 = 1LZ` at `(20, 0)`, 0 undefined slots, boot states `{0..3}`,
    core states `{4..41}`, unused core slot `(19, 1)` mapped to `E1 = (4, 1)`. -/
def bb42 : TM := [
  [some ⟨1, true, some 1⟩, some ⟨1, true, some 0⟩],
  [some ⟨0, false, some 2⟩, some ⟨1, false, some 1⟩],
  [some ⟨1, true, some 3⟩, some ⟨1, false, some 3⟩],
  [some ⟨1, false, some 0⟩, some ⟨1, false, some 4⟩],
  [some ⟨0, false, some 5⟩, some ⟨0, false, some 2⟩],
  [some ⟨1, true, some 6⟩, some ⟨1, false, some 8⟩],
  [some ⟨0, true, some 7⟩, some ⟨0, false, some 5⟩],
  [some ⟨0, true, some 11⟩, some ⟨1, true, some 6⟩],
  [some ⟨1, false, some 9⟩, some ⟨0, false, some 25⟩],
  [some ⟨1, true, some 11⟩, some ⟨1, false, some 10⟩],
  [some ⟨0, false, some 9⟩, some ⟨1, false, some 41⟩],
  [some ⟨1, false, some 12⟩, some ⟨1, true, some 7⟩],
  [some ⟨0, false, some 8⟩, some ⟨1, true, some 13⟩],
  [some ⟨1, false, some 25⟩, some ⟨1, true, some 14⟩],
  [some ⟨1, true, some 13⟩, some ⟨0, true, some 15⟩],
  [some ⟨0, true, some 16⟩, some ⟨0, true, some 16⟩],
  [some ⟨1, true, some 20⟩, some ⟨0, true, some 17⟩],
  [some ⟨0, true, some 18⟩, some ⟨0, true, some 18⟩],
  [some ⟨0, true, some 19⟩, some ⟨1, true, some 21⟩],
  [some ⟨0, false, some 41⟩, some ⟨1, false, some 16⟩],
  [some ⟨1, false, none⟩, some ⟨1, true, some 18⟩],
  [some ⟨1, false, some 18⟩, some ⟨0, true, some 22⟩],
  [some ⟨0, false, some 34⟩, some ⟨0, true, some 23⟩],
  [some ⟨1, false, some 24⟩, some ⟨1, false, some 24⟩],
  [some ⟨1, false, some 4⟩, some ⟨0, false, some 36⟩],
  [some ⟨0, false, some 39⟩, some ⟨0, true, some 26⟩],
  [some ⟨1, false, some 27⟩, some ⟨1, true, some 7⟩],
  [some ⟨0, false, some 28⟩, some ⟨0, true, some 32⟩],
  [some ⟨0, false, some 29⟩, some ⟨1, false, some 27⟩],
  [some ⟨0, false, some 30⟩, some ⟨1, false, some 28⟩],
  [some ⟨0, false, some 31⟩, some ⟨0, true, some 14⟩],
  [some ⟨0, true, some 32⟩, some ⟨1, true, some 33⟩],
  [some ⟨0, true, some 31⟩, some ⟨1, true, some 31⟩],
  [some ⟨0, true, some 31⟩, some ⟨0, true, some 18⟩],
  [some ⟨1, false, some 35⟩, some ⟨0, true, some 12⟩],
  [some ⟨1, true, some 26⟩, some ⟨1, false, some 23⟩],
  [some ⟨0, false, some 37⟩, some ⟨1, false, some 38⟩],
  [some ⟨1, false, some 34⟩, some ⟨1, false, some 36⟩],
  [some ⟨0, false, some 36⟩, some ⟨0, true, some 32⟩],
  [some ⟨0, false, some 40⟩, some ⟨1, false, some 25⟩],
  [some ⟨1, true, some 13⟩, some ⟨1, false, some 39⟩],
  [some ⟨0, false, some 10⟩, some ⟨0, true, some 6⟩]
]

abbrev BB42_BHO_TNF : TM := bb42

abbrev bb42_halt : TM := haltLift bb42

/-- Exact 16 mirrored macro ports of `BPSS_H15_s1` (`bpss16Macro`) inside `bb42`. -/
def bb42Ports : Nat → Nat × Nat
  |  0 => (14, 0)  -- S0
  |  1 => (16, 0)  -- S1
  |  2 => (18, 0)  -- M
  |  3 => (22, 0)  -- CHK
  |  4 => (36, 1)  -- F0
  |  5 => (28, 1)  -- F1
  |  6 => (31, 0)  -- B
  |  7 => (34, 1)  -- P0
  |  8 => ( 4, 1)  -- P1_CHK
  |  9 => (30, 1)  -- P1_F1
  | 10 => (23, 1)  -- F0_S
  | 11 => (12, 0)  -- K_C
  | 12 => ( 8, 1)  -- G
  | 13 => (10, 1)  -- P
  | 14 => (39, 1)  -- F_CP
  | _  => ( 7, 0)  -- R

def origToTnf : Nat → Nat
  |  0 => 0
  |  1 => 1
  |  2 => 2
  |  3 => 3
  |  4 => 36
  |  5 => 28
  |  6 => 39
  |  7 => 8
  |  8 => 23
  |  9 => 21
  | 10 => 11
  | 11 => 6
  | 12 => 13
  | 13 => 32
  | 14 => 33
  | 15 => 19
  | 16 => 15
  | 17 => 20
  | 18 => 17
  | 19 => 30
  | 20 => 26
  | 21 => 10
  | 22 => 34
  | 23 => 4
  | 24 => 31
  | 25 => 22
  | 26 => 9
  | 27 => 38
  | 28 => 41
  | 29 => 35
  | 30 => 25
  | 31 => 27
  | 32 => 37
  | 33 => 24
  | 34 => 29
  | 35 => 5
  | 36 => 40
  | 37 => 12
  | 38 => 18
  | 39 => 7
  | 40 => 14
  | _  => 16

def tnfToOrig : Nat → Nat
  |  0 => 0
  |  1 => 1
  |  2 => 2
  |  3 => 3
  |  4 => 23
  |  5 => 35
  |  6 => 11
  |  7 => 39
  |  8 => 7
  |  9 => 26
  | 10 => 21
  | 11 => 10
  | 12 => 37
  | 13 => 12
  | 14 => 40
  | 15 => 16
  | 16 => 41
  | 17 => 18
  | 18 => 38
  | 19 => 15
  | 20 => 17
  | 21 => 9
  | 22 => 25
  | 23 => 8
  | 24 => 33
  | 25 => 30
  | 26 => 20
  | 27 => 31
  | 28 => 5
  | 29 => 34
  | 30 => 19
  | 31 => 24
  | 32 => 13
  | 33 => 14
  | 34 => 22
  | 35 => 29
  | 36 => 4
  | 37 => 32
  | 38 => 27
  | 39 => 6
  | 40 => 36
  | _  => 28

def coreToTnf : Nat → Nat
  |  0 => 36
  |  1 => 28
  |  2 => 39
  |  3 => 8
  |  4 => 23
  |  5 => 21
  |  6 => 11
  |  7 => 6
  |  8 => 13
  |  9 => 32
  | 10 => 33
  | 11 => 19
  | 12 => 15
  | 13 => 20
  | 14 => 17
  | 15 => 30
  | 16 => 26
  | 17 => 10
  | 18 => 34
  | 19 => 4
  | 20 => 31
  | 21 => 22
  | 22 => 9
  | 23 => 38
  | 24 => 41
  | 25 => 35
  | 26 => 25
  | 27 => 27
  | 28 => 37
  | 29 => 24
  | 30 => 29
  | 31 => 5
  | 32 => 40
  | 33 => 12
  | 34 => 18
  | 35 => 7
  | 36 => 14
  | _  => 16

def tnfToCore : Nat → Option Nat
  |  0 => none
  |  1 => none
  |  2 => none
  |  3 => none
  |  4 => some 19
  |  5 => some 31
  |  6 => some 7
  |  7 => some 35
  |  8 => some 3
  |  9 => some 22
  | 10 => some 17
  | 11 => some 6
  | 12 => some 33
  | 13 => some 8
  | 14 => some 36
  | 15 => some 12
  | 16 => some 37
  | 17 => some 14
  | 18 => some 34
  | 19 => some 11
  | 20 => some 13
  | 21 => some 5
  | 22 => some 21
  | 23 => some 4
  | 24 => some 29
  | 25 => some 26
  | 26 => some 16
  | 27 => some 27
  | 28 => some 1
  | 29 => some 30
  | 30 => some 15
  | 31 => some 20
  | 32 => some 9
  | 33 => some 10
  | 34 => some 18
  | 35 => some 25
  | 36 => some 0
  | 37 => some 28
  | 38 => some 23
  | 39 => some 2
  | 40 => some 32
  | 41 => some 24
  | _  => none

/-- Core states are `{4..41}` (`E..q`); the 4 pure boot states are `{0, 1, 2, 3}` (`A..D`). -/
def bb42IsCore (q : Nat) : Bool := decide (4 ≤ q)

/-- Slot guard excluding the reused dead slot `E1 = (4, 1)` (image of unused core slot `(19, 1)`). -/
def bb42NotE1 (q s : Nat) : Bool := !(q == 4 && s == 1)

/-! ## Part 3: Well-Formedness, `1RB`-TNF, Unique Halt, Exact Graph Isomorphisms & Core Closure -/

/-- `bb42` (`BB42_BHO_TNF`) has 42 states, 0 undefined transitions, and all 84 slots valid. -/
theorem bb42_well_formed :
    bb42.length = 42 ∧
    wellFormedBinaryTM bb42 = true := by
  decide

/-- Canonical `1RB`-TNF entry condition: `A0 = 1RB` (`write = 1, right = true, next = 1`). -/
theorem bb42_starts_1RB :
    (bb42[0]?.bind (fun row => row[0]?)).join = some ⟨1, true, some 1⟩ := by
  decide

/-- Unique explicit halt transition: `countHalts bb42 = 1` at `U0 = 1LZ` (`q = 20, s = 0`). -/
theorem bb42_unique_halt :
    countHalts bb42 = 1 ∧
    (bb42[20]?.bind (fun row => row[0]?)).join = some ⟨1, false, none⟩ := by
  decide

/-- Exact mirrored (`L <-> R`) graph isomorphism between the unmirrored `1LB` form `bb42_orig`
    and canonical `1RB`-TNF `bb42` (`BB42_BHO_TNF`). -/
theorem bb42_iso_champion :
    bb42_orig.length = 42 ∧
    wellFormedBinaryTM bb42_orig = true ∧
    checkMirroredIso bb42_orig bb42 origToTnf tnfToOrig = true := by
  decide

/-- Exact mirrored (`L <-> R`) graph embedding of `bpss38_core` (38 states, 75 defined slots)
    into states `{4..41}` of `bb42`, mapping unused core slot `(19, 1)` to `E1 = (4, 1)`
    and leaving `{0, 1, 2, 3}` (`A..D`) as the 4 pure boot states. -/
theorem bb42_iso_core38 :
    bpss38_core.length = 38 ∧
    (bpss38_core[19]?.bind (fun row => row[1]?)).join = none ∧
    coreToTnf 19 = 4 ∧
    checkMirroredEmbedding bpss38_core bb42 coreToTnf tnfToCore (fun q => !bb42IsCore q) = true := by
  decide

theorem bb42_valid_targets : ValidTargets bb42 :=
  validTargets_of_wellFormed bb42_well_formed.2

/-- Algebraic Core Closure Except Dead Slot `E1`: EVERY SINGLE ONE of the 75 core transitions
    `(q, s)` with `4 ≤ q < 42` and `(q, s) ≠ (4, 1)` stays strictly inside `{4..41}` (or halts)
    and NEVER transitions into boot states `{0, 1, 2, 3}`! -/
theorem bb42_core_closed_except_E1 :
    CoreClosedExceptSlot bb42 bb42IsCore bb42NotE1 :=
  checkCoreClosedExceptSlot_sound (by decide)

/-! ## Part 4: Complete 51/51 Active-Window Bisimulation & 43/43 Fused-Window Certificate on `bb42` -/

/-- All 50/50 active non-halting single-cell transitions of `BPSS_H15_s1` (`bpss16Macro`) proved
    directly on canonical `1RB`-TNF `bb42`, explicitly certifying ZERO visits to boot states `{0..3}`
    AND ZERO executions of dead slot `E1 = (4, 1)`! -/
theorem bb42_sim50_avoiding :
    Simulates50AvoidingSlotMir bb42 bb42IsCore bb42NotE1 bb42Ports := by
  intro q s w' right q' h
  by_cases hq : q < 16
  · by_cases hs : s < 4
    · match q, hq, s, hs with
      | 0, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨4, by decide⟩
      | 0, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 0, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 0, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 1, _, 0, _ => simp [bpss16Macro] at h
      | 1, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 1, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 1, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 2, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 2, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨4, by decide⟩
      | 2, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨4, by decide⟩
      | 2, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 3, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 3, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 3, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 3, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 4, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 4, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 5, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 5, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 5, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 5, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 6, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 6, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 6, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 6, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 7, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 7, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 7, _, 2, _ => simp [bpss16Macro] at h
      | 7, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 8, _, 0, _ => simp [bpss16Macro] at h
      | 8, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 8, _, 2, _ => simp [bpss16Macro] at h
      | 8, _, 3, _ => simp [bpss16Macro] at h
      | 9, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 9, _, 1, _ => simp [bpss16Macro] at h
      | 9, _, 2, _ => simp [bpss16Macro] at h
      | 9, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨1, by decide⟩
      | 10, _, 0, _ => simp [bpss16Macro] at h
      | 10, _, 1, _ => simp [bpss16Macro] at h
      | 10, _, 2, _ => simp [bpss16Macro] at h
      | 10, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 11, _, 0, _ => simp [bpss16Macro] at h
      | 11, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨4, by decide⟩
      | 11, _, 2, _ => simp [bpss16Macro] at h
      | 11, _, 3, _ => simp [bpss16Macro] at h
      | 12, _, 0, _ => simp [bpss16Macro] at h
      | 12, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 12, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 12, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨4, by decide⟩
      | 13, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 13, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 13, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 13, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 14, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨5, by decide⟩
      | 14, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 14, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 14, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 15, _, 0, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
      | 15, _, 1, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 15, _, 2, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨2, by decide⟩
      | 15, _, 3, _ =>
        simp [bpss16Macro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨3, by decide⟩
    · match q, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
        simp [bpss16Macro] at h
        have hlt : 4 ≤ s := by omega
        have hnone : ∀ (r : List (Option Act)), r.length = 4 → r[s]? = none :=
          fun r hr => List.getElem?_eq_none (by omega)
        rw [hnone _ rfl] at h; simp at h
  · have hlt : bpss16Macro.length ≤ q := by simp [bpss16Macro]; omega
    simp [List.getElem?_eq_none hlt] at h

/-- 51st active macro window (`S1:. -> Z`) framed directly on `haltLift bb42`:
    2 binary steps (`16@0 -> 20@1 -> 42@0`), turning `[0, 0] -> [1, 1]` (`#`, adding 2 ones)
    without touching any exterior block and NEVER touching `{0..3}` or dead slot `E1 = (4, 1)`! -/
theorem bb42_halt_window (pre post : W) :
    PathAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 2
      (frame pre post ⟨16, 0, [0, 0]⟩)
      (frame pre post ⟨bb42.length, 0, [1, 1]⟩) :=
  framedAvoidingSlot (by decide) pre post

/-- Complete 51/51 active-window bisimulation (`50` non-halting + `1` framed halt `S1:. -> Z`)
    proved directly on canonical `1RB`-TNF `bb42`, explicitly certifying ZERO transitions enter
    boot states `{0..3}` or execute dead slot `E1 = (4, 1)`! -/
theorem bb42_sim_all_avoiding :
    Simulates51AvoidingSlotMir bb42 bb42IsCore bb42NotE1 bb42Ports :=
  ⟨bb42_sim50_avoiding, ⟨2, 0, [1, 1], rfl, by decide, by decide⟩⟩

/-- Plain 51/51 active-window bisimulation `Simulates51Mir` on `bb42`. -/
theorem bb42_sim51 : Simulates51Mir bb42 bb42Ports :=
  bb42_sim_all_avoiding.toSimulates51Mir

/-- Explicit list of all 43 canonical fused windows of `BPSS_H15_s1` mirrored onto
    canonical `1RB`-TNF `bb42`. -/
def fused43Windows : List (Bool × Nat × C × C) := [
  (false, 2, ⟨14, 0, [1, 0]⟩, ⟨16, 2, [0, 0]⟩),
  (false, 2, ⟨14, 0, [0, 1]⟩, ⟨14, 2, [1, 1]⟩),
  (false, 2, ⟨14, 0, [1, 1]⟩, ⟨16, 2, [0, 0]⟩),
  (true, 2, ⟨16, 0, [0, 0]⟩, ⟨42, 0, [1, 1]⟩),
  (false, 2, ⟨16, 0, [1, 0]⟩, ⟨18, 2, [0, 0]⟩),
  (false, 2, ⟨16, 0, [0, 1]⟩, ⟨18, 2, [1, 1]⟩),
  (false, 2, ⟨16, 0, [1, 1]⟩, ⟨18, 2, [0, 0]⟩),
  (false, 3, ⟨18, 0, [0, 0]⟩, ⟨10, -1, [0, 0]⟩),
  (false, 4, ⟨18, 0, [1, 0]⟩, ⟨22, 2, [1, 0]⟩),
  (false, 4, ⟨18, 0, [0, 1]⟩, ⟨18, 2, [1, 1]⟩),
  (false, 2, ⟨18, 0, [1, 1]⟩, ⟨22, 2, [1, 0]⟩),
  (false, 2, ⟨31, 0, [0, 0]⟩, ⟨31, 2, [0, 0]⟩),
  (false, 2, ⟨31, 0, [1, 0]⟩, ⟨31, 2, [1, 0]⟩),
  (false, 2, ⟨31, 0, [0, 1]⟩, ⟨31, 2, [0, 1]⟩),
  (false, 2, ⟨31, 0, [1, 1]⟩, ⟨18, 2, [1, 0]⟩),
  (false, 3, ⟨7, 0, [0, 0]⟩, ⟨8, -1, [0, 1]⟩),
  (false, 2, ⟨7, 0, [1, 0]⟩, ⟨7, 2, [1, 0]⟩),
  (false, 2, ⟨7, 0, [0, 1]⟩, ⟨7, 2, [0, 1]⟩),
  (false, 3, ⟨7, 0, [1, 1]⟩, ⟨8, -1, [1, 0]⟩),
  (false, 2, ⟨36, 1, [1, 0]⟩, ⟨36, -1, [1, 0]⟩),
  (false, 2, ⟨36, 1, [0, 1]⟩, ⟨36, -1, [0, 1]⟩),
  (false, 3, ⟨36, 1, [1, 1]⟩, ⟨31, 2, [0, 1]⟩),
  (false, 2, ⟨28, 1, [1, 0]⟩, ⟨28, -1, [1, 0]⟩),
  (false, 2, ⟨28, 1, [0, 1]⟩, ⟨28, -1, [0, 1]⟩),
  (false, 3, ⟨28, 1, [1, 1]⟩, ⟨31, 2, [0, 1]⟩),
  (false, 2, ⟨8, 1, [1, 0]⟩, ⟨10, -1, [1, 1]⟩),
  (false, 2, ⟨8, 1, [0, 1]⟩, ⟨39, -1, [0, 0]⟩),
  (false, 5, ⟨10, 1, [0, 0]⟩, ⟨14, 2, [1, 1]⟩),
  (false, 2, ⟨10, 1, [1, 0]⟩, ⟨10, -1, [1, 0]⟩),
  (false, 2, ⟨10, 1, [0, 1]⟩, ⟨10, -1, [0, 1]⟩),
  (false, 5, ⟨10, 1, [1, 1]⟩, ⟨7, 2, [1, 0]⟩),
  (false, 5, ⟨39, 1, [0, 0]⟩, ⟨7, 2, [0, 1]⟩),
  (false, 2, ⟨39, 1, [1, 0]⟩, ⟨39, -1, [1, 0]⟩),
  (false, 2, ⟨39, 1, [0, 1]⟩, ⟨39, -1, [0, 1]⟩),
  (false, 3, ⟨39, 1, [1, 1]⟩, ⟨7, 2, [0, 1]⟩),
  (false, 5, ⟨22, 4, [1, 1, 1, 0, 0, 0]⟩, ⟨36, -1, [0, 1, 1, 1, 0, 0]⟩),
  (false, 5, ⟨22, 4, [1, 1, 1, 0, 0, 1]⟩, ⟨36, -1, [0, 1, 1, 1, 0, 1]⟩),
  (false, 9, ⟨22, 4, [1, 1, 1, 0, 1, 0]⟩, ⟨28, -1, [0, 1, 1, 0, 1, 1]⟩),
  (false, 9, ⟨22, 4, [1, 1, 1, 0, 1, 1]⟩, ⟨28, -1, [0, 1, 1, 0, 1, 1]⟩),
  (false, 7, ⟨36, 3, [0, 0, 0, 0]⟩, ⟨7, 4, [1, 1, 1, 0]⟩),
  (false, 7, ⟨36, 3, [1, 1, 0, 0]⟩, ⟨7, 4, [1, 0, 0, 1]⟩),
  (false, 7, ⟨28, 3, [0, 0, 0, 0]⟩, ⟨31, 4, [0, 0, 0, 0]⟩),
  (false, 7, ⟨28, 3, [1, 1, 0, 0]⟩, ⟨7, 4, [1, 0, 0, 1]⟩)
]

private def checkFused43 : Bool :=
  fused43Windows.length == 43 &&
  fused43Windows.all fun (isHalt, k, c0, c1) =>
    if isHalt then
      runAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 k c0 == some c1
    else
      runAvoidingSlot bb42 bb42IsCore bb42NotE1 k c0 == some c1

/-- All 43/43 canonical fused windows of `BPSS_H15_s1` pass directly
    on `bb42` framed in arbitrary `pre, post`, never entering `{0..3}` or executing `E1 = (4, 1)`! -/
theorem bb42_fused43_avoiding :
    fused43Windows.length = 43 ∧
    ∀ isHalt k c0 c1,
      (isHalt, k, c0, c1) ∈ fused43Windows →
      ∀ pre post : W,
        if isHalt then
          PathAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 k
            (frame pre post c0) (frame pre post c1)
        else
          PathAvoidingSlot bb42 bb42IsCore bb42NotE1 k
            (frame pre post c0) (frame pre post c1) := by
  have hchk : checkFused43 = true := by decide
  have hparts := (Bool.and_eq_true _ _).mp hchk
  refine ⟨beq_iff_eq.mp hparts.1, ?_⟩
  intro isHalt k c0 c1 hmem pre post
  have hall := List.all_eq_true.mp hparts.2 (isHalt, k, c0, c1) hmem
  cases isHalt with
  | true =>
    simp only [↓reduceIte, beq_iff_eq] at hall ⊢
    exact framedAvoidingSlot hall pre post
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hall ⊢
    exact framedAvoidingSlot hall pre post

/-! ## Part 5: Exact Framed Halt Lifting (`Sigma >= 2*(#_pre + 1) >= #_halted`) & Concrete Corollaries -/

/-- Exact Framed Halt Lifting Theorem on `BB42_BHO_TNF`:
    ANY multi-step `BPSS_H15_s1` (`bpss16Macro`) execution reaching `S1:.` lifts to physical binary
    halting at `q = 42` in `haltLift bb42`, NEVER entering boot states `{0..3}` and NEVER executing
    dead slot `E1 = (4, 1)`, with exact final-ones lower bound
    **`Sigma = countOnes w_fin ≥ 2 * (countSym sHash c_pre.w + 1)`** (hence `≥ #_halted ≥ #_pre`)! -/
theorem bb42_halt_lift {n : Nat} {c c_pre : C}
    (hp : Path bpss16Macro n c c_pre)
    (hq : c_pre.q = qS1) (hnn : ¬ (c_pre.h < 0)) (hread : c_pre.w[c_pre.h.toNat]? = some sDot)
    (hok0 : bb42IsCore (bb42Ports c.q).1 = true) :
    ∃ k h_fin w_fin,
      PathAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 k
        (encCfgMir bb42Ports c) ⟨bb42.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ 2 * (countSym sHash c_pre.w + 1) :=
  bpss_halt_path_sim_avoiding_slot bb42_valid_targets bb42_sim_all_avoiding hok0 hp hq hnn hread

/-- Concrete lifted physical halt on `1 = [(0,0)]` (`n0 = 1`): halts avoiding `{0..3}` & `E1`,
    with `2` halted `#` blocks (`Sigma = countOnes w_fin ≥ 4 ≥ 2`). -/
theorem bb42_halts_one :
    ∃ k h_fin w_fin,
      PathAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 k
        (encCfgMir bb42Ports ⟨qS0, 1, [0, 1, 3]⟩) ⟨bb42.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ 4 :=
  bb42_halt_lift (by simpa [frame] using bpss_prehalt_one [] []) rfl (by decide) rfl (by decide)

/-- Concrete lifted physical halt on `w = [(0,0),(1,0)]` (`n0 = 1`): halts avoiding `{0..3}` & `E1`,
    with `7` halted `#` blocks (`Sigma = countOnes w_fin ≥ 14 ≥ 7`). -/
theorem bb42_halts_omega :
    ∃ k h_fin w_fin,
      PathAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 k
        (encCfgMir bb42Ports ⟨qS0, 3, [0, 1, 2, 1, 3, 0, 0, 0]⟩) ⟨bb42.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ 14 :=
  bb42_halt_lift (by simpa [frame] using bpss_prehalt_omega [] []) rfl (by decide) rfl (by decide)

/-- Concrete lifted physical halt on `omega^omega = [(0,0),(1,0),(2,0)]` (`(((` = `OCOCO#`, `n0 = 1`): halts avoiding `{0..3}` & `E1`,
    with `19` halted `#` blocks (`Sigma = countOnes w_fin ≥ 38 ≥ 19`). -/
theorem bb42_halts_omega_omega :
    ∃ k h_fin w_fin,
      PathAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 k
        (encCfgMir bb42Ports ⟨qS0, 5, [0, 1, 2, 1, 2, 1, 3] ++ List.replicate 13 0⟩)
        ⟨bb42.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ 38 :=
  bb42_halt_lift (by simpa [frame] using bpss_prehalt_omega_omega [] []) rfl (by decide) rfl (by decide)

/-- Concrete lifted physical halt on `eps_0 = [(0,0),(1,1)]` (`n0 = 1`): halts avoiding `{0..3}` & `E1`,
    with `19` halted `#` blocks (`Sigma = countOnes w_fin ≥ 38 ≥ 19`). -/
theorem bb42_halts_eps0 :
    ∃ k h_fin w_fin,
      PathAvoidingSlot bb42_halt (fun q => bb42IsCore q || q == bb42.length) bb42NotE1 k
        (encCfgMir bb42Ports ⟨qS0, 4, [0, 1, 2, 1, 1, 3] ++ List.replicate 14 0⟩)
        ⟨bb42.length, h_fin, w_fin⟩ ∧
      countOnes w_fin ≥ 38 :=
  bb42_halt_lift (by simpa [frame] using bpss_prehalt_eps0 [] []) rfl (by decide) rfl (by decide)

/-! ## Part 6: Fast O(1) Zipper Evaluator, Blank-Tape `0^∞` Boot (`495 -> 496 -> 508`), TNF Order & Milestones -/

/-- O(1) pattern-matched non-halting transition function for `bb42`. -/
def bb42Delta : Q42 → Bool → Option (ZipAct Q42 Bool)
  | .q0, false => some ⟨true, true, .q1⟩
  | .q0, true => some ⟨true, true, .q0⟩
  | .q1, false => some ⟨false, false, .q2⟩
  | .q1, true => some ⟨true, false, .q1⟩
  | .q2, false => some ⟨true, true, .q3⟩
  | .q2, true => some ⟨true, false, .q3⟩
  | .q3, false => some ⟨true, false, .q0⟩
  | .q3, true => some ⟨true, false, .q4⟩
  | .q4, false => some ⟨false, false, .q5⟩
  | .q4, true => some ⟨false, false, .q2⟩
  | .q5, false => some ⟨true, true, .q6⟩
  | .q5, true => some ⟨true, false, .q8⟩
  | .q6, false => some ⟨false, true, .q7⟩
  | .q6, true => some ⟨false, false, .q5⟩
  | .q7, false => some ⟨false, true, .q11⟩
  | .q7, true => some ⟨true, true, .q6⟩
  | .q8, false => some ⟨true, false, .q9⟩
  | .q8, true => some ⟨false, false, .q25⟩
  | .q9, false => some ⟨true, true, .q11⟩
  | .q9, true => some ⟨true, false, .q10⟩
  | .q10, false => some ⟨false, false, .q9⟩
  | .q10, true => some ⟨true, false, .q41⟩
  | .q11, false => some ⟨true, false, .q12⟩
  | .q11, true => some ⟨true, true, .q7⟩
  | .q12, false => some ⟨false, false, .q8⟩
  | .q12, true => some ⟨true, true, .q13⟩
  | .q13, false => some ⟨true, false, .q25⟩
  | .q13, true => some ⟨true, true, .q14⟩
  | .q14, false => some ⟨true, true, .q13⟩
  | .q14, true => some ⟨false, true, .q15⟩
  | .q15, false => some ⟨false, true, .q16⟩
  | .q15, true => some ⟨false, true, .q16⟩
  | .q16, false => some ⟨true, true, .q20⟩
  | .q16, true => some ⟨false, true, .q17⟩
  | .q17, false => some ⟨false, true, .q18⟩
  | .q17, true => some ⟨false, true, .q18⟩
  | .q18, false => some ⟨false, true, .q19⟩
  | .q18, true => some ⟨true, true, .q21⟩
  | .q19, false => some ⟨false, false, .q41⟩
  | .q19, true => some ⟨true, false, .q16⟩
  | .q20, false => none
  | .q20, true => some ⟨true, true, .q18⟩
  | .q21, false => some ⟨true, false, .q18⟩
  | .q21, true => some ⟨false, true, .q22⟩
  | .q22, false => some ⟨false, false, .q34⟩
  | .q22, true => some ⟨false, true, .q23⟩
  | .q23, false => some ⟨true, false, .q24⟩
  | .q23, true => some ⟨true, false, .q24⟩
  | .q24, false => some ⟨true, false, .q4⟩
  | .q24, true => some ⟨false, false, .q36⟩
  | .q25, false => some ⟨false, false, .q39⟩
  | .q25, true => some ⟨false, true, .q26⟩
  | .q26, false => some ⟨true, false, .q27⟩
  | .q26, true => some ⟨true, true, .q7⟩
  | .q27, false => some ⟨false, false, .q28⟩
  | .q27, true => some ⟨false, true, .q32⟩
  | .q28, false => some ⟨false, false, .q29⟩
  | .q28, true => some ⟨true, false, .q27⟩
  | .q29, false => some ⟨false, false, .q30⟩
  | .q29, true => some ⟨true, false, .q28⟩
  | .q30, false => some ⟨false, false, .q31⟩
  | .q30, true => some ⟨false, true, .q14⟩
  | .q31, false => some ⟨false, true, .q32⟩
  | .q31, true => some ⟨true, true, .q33⟩
  | .q32, false => some ⟨false, true, .q31⟩
  | .q32, true => some ⟨true, true, .q31⟩
  | .q33, false => some ⟨false, true, .q31⟩
  | .q33, true => some ⟨false, true, .q18⟩
  | .q34, false => some ⟨true, false, .q35⟩
  | .q34, true => some ⟨false, true, .q12⟩
  | .q35, false => some ⟨true, true, .q26⟩
  | .q35, true => some ⟨true, false, .q23⟩
  | .q36, false => some ⟨false, false, .q37⟩
  | .q36, true => some ⟨true, false, .q38⟩
  | .q37, false => some ⟨true, false, .q34⟩
  | .q37, true => some ⟨true, false, .q36⟩
  | .q38, false => some ⟨false, false, .q36⟩
  | .q38, true => some ⟨false, true, .q32⟩
  | .q39, false => some ⟨false, false, .q40⟩
  | .q39, true => some ⟨true, false, .q25⟩
  | .q40, false => some ⟨true, true, .q13⟩
  | .q40, true => some ⟨true, false, .q39⟩
  | .q41, false => some ⟨false, false, .q10⟩
  | .q41, true => some ⟨false, true, .q6⟩

theorem bb42Delta_sound : DeltaZSound bb42 Q42.toNat boolToNat bb42Delta := by
  intro q s a h
  cases q <;> cases s <;> simp [bb42Delta] at h <;> subst a <;> rfl

/-- Exact 40-bit tape snapshot at step `495` (and step `496`, since `E0` writes `0` over `0`). -/
def boot495Bits : W :=
  [0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0]

private def bootStartZ : ZipCfg Q42 Bool :=
  ⟨.q0, List.replicate 34 false, false, List.replicate 5 false⟩

private def boot495Z : ZipCfg Q42 Bool :=
  ⟨.q4,
   (boot495Bits.take 3).reverse.map natToBool,
   false,
   (boot495Bits.drop 4).map natToBool⟩

private def boot496Z : ZipCfg Q42 Bool :=
  ⟨.q5,
   (boot495Bits.take 2).reverse.map natToBool,
   false,
   (boot495Bits.drop 3).map natToBool⟩

private theorem bb42_boot_495_z :
    runZPowers bb42Delta [8, 7, 6, 5, 3, 2, 1, 0] bootStartZ = some boot495Z := rfl

private theorem bb42_boot_496_z :
    runZPowers bb42Delta [8, 7, 6, 5, 4] bootStartZ = some boot496Z := rfl

/-- Spotless blank-tape execution from `A@0` in `0^∞` (`List.replicate 40 0`, framed in arbitrary `pre, post`)
    to step `495`: immediately after the final boot transition `D1 -> 1LE`, landing on `E@3` reading `0`
    (the live core handoff `E0 = (4, 0)`)! -/
theorem bb42_boot_495 (pre post : W) :
    Path bb42 495
      (frame pre post ⟨0, 34, List.replicate 40 0⟩)
      (frame pre post ⟨4, 3, boot495Bits⟩) := by
  have h := runZPowers_sound bb42Delta_sound [8, 7, 6, 5, 3, 2, 1, 0] bb42_boot_495_z
  have hsum : sumPowers [8, 7, 6, 5, 3, 2, 1, 0] = 495 := rfl
  have hstart : bootStartZ.toC Q42.toNat boolToNat = ⟨0, 34, List.replicate 40 0⟩ := rfl
  have hend : boot495Z.toC Q42.toNat boolToNat = ⟨4, 3, boot495Bits⟩ := rfl
  rw [hsum, hstart, hend] at h
  exact framed h pre post

/-- Permanent Boot Exit (`handoff_step = 496`): spotless blank-tape execution from `A@0` in `0^∞`
    executes live `E0 = (4, 0)` at step `496` and exits permanently into core state `5 = F`! -/
theorem bb42_boot_exit (pre post : W) :
    Path bb42 496
      (frame pre post ⟨0, 34, List.replicate 40 0⟩)
      (frame pre post ⟨5, 2, boot495Bits⟩) := by
  have h := runZPowers_sound bb42Delta_sound [8, 7, 6, 5, 4] bb42_boot_496_z
  have hsum : sumPowers [8, 7, 6, 5, 4] = 496 := rfl
  have hstart : bootStartZ.toC Q42.toNat boolToNat = ⟨0, 34, List.replicate 40 0⟩ := rfl
  have hend : boot496Z.toC Q42.toNat boolToNat = ⟨5, 2, boot495Bits⟩ := rfl
  rw [hsum, hstart, hend] at h
  exact framed h pre post

/-- Steps `495 -> 508` (`13` steps from live `E0 = (4, 0)` to Turn 0 `S0`): certified `PathAvoidingSlot`,
    NEVER re-entering boot states `{0..3}` and NEVER executing dead slot `E1 = (4, 1)`! -/
theorem bb42_handoff_495_to_508_avoiding (pre post : W) :
    PathAvoidingSlot bb42 bb42IsCore bb42NotE1 13
      (frame pre post ⟨4, 3, boot495Bits⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 18, turn0Word⟩)) :=
  framedAvoidingSlot (by decide) pre post

/-- Spotless blank-tape execution from `A@0` in `0^∞` (`List.replicate 40 0`, framed in arbitrary `pre, post`)
    to step **`508`**: lands on exact Turn 0
    `[(0,0), (1,1), (2,1), (3,1), (4,1), (5,1), (6,1)]` (`([[[[[[`, `fuel = 1`)
    with **ZERO stray marks anywhere on the entire infinite tape**! -/
theorem bb42_boot_to_turn0 (pre post : W) :
    Path bb42 508
      (frame pre post ⟨0, 34, List.replicate 40 0⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 18, turn0Word⟩)) := by
  have h1 := bb42_boot_495 pre post
  have h2 := (bb42_handoff_495_to_508_avoiding pre post).toPath
  exact join h1 h2

/-! ### Strict `1RB`-TNF First-Occurrence State Visitation Order (`0..41` by Step `944`) -/

def trackFirstSeen (delta : Q42 → Bool → Option (ZipAct Q42 Bool)) :
    Nat → ZipCfg Q42 Bool → List Nat → Option (List Nat)
  | 0, _, seen => some seen
  | n + 1, z, seen =>
    match stepZ delta z with
    | none => none
    | some z' =>
      let qn := z'.q.toNat
      let seen' := if seen.contains qn then seen else seen ++ [qn]
      trackFirstSeen delta n z' seen'

def tnfStartZ : ZipCfg Q42 Bool :=
  ⟨.q0, List.replicate 34 false, false, List.replicate 6 false⟩

/-- Soundness of `trackFirstSeen`: whenever `trackFirstSeen` returns `some l`, the underlying TM `bb42`
    executes a genuine `n`-step `Path` from `z.toC`. -/
theorem trackFirstSeen_sound {n : Nat} {z : ZipCfg Q42 Bool} {seen l : List Nat}
    (h : trackFirstSeen bb42Delta n z seen = some l) :
    ∃ z' : ZipCfg Q42 Bool, Path bb42 n (z.toC Q42.toNat boolToNat) (z'.toC Q42.toNat boolToNat) := by
  induction n generalizing z seen with
  | zero => exact ⟨z, rfl⟩
  | succ n ih =>
    simp only [trackFirstSeen] at h
    cases hs : stepZ bb42Delta z with
    | none => simp [hs] at h
    | some z1 =>
      simp only [hs] at h
      have hp1 : step bb42 (z.toC Q42.toNat boolToNat) = some (z1.toC Q42.toNat boolToNat) :=
        stepZ_sound bb42Delta_sound hs
      obtain ⟨z', hrest⟩ := ih h
      exact ⟨z', by simpa [Path, run, hp1] using hrest⟩

/-- Strict `1RB`-TNF Visitation Order Theorem: starting from `A@0` on `0^∞` (`List.replicate 41 0`),
    `bb42` visits ALL 42 states in strictly increasing first-occurrence order `[0, 1, ..., 41]` by step `944`! -/
theorem bb42_tnf_visits_all_42 :
    trackFirstSeen bb42Delta 944 tnfStartZ [0] = some (List.range 42) := rfl

/-! ### End-to-End Lifted Infinite-Blank-Tape Milestones (`Turn 0 -> Turn 1 -> Turn 36`, `fuel = 7` / `10`) -/

/-- Spotless blank-tape execution from `A@0` in `0^∞` (`List.replicate 44 0`, framed in arbitrary `pre, post`)
    to exact Turn 1 (`[(0,0),(1,1),(2,1),(3,1),(4,1),(5,1),(6,0),(7,0)]` = `([[[[[((`, `508` boot + `245` macro steps)! -/
theorem bb42_to_turn1 (pre post : W) :
    ∃ k, Path bb42 (508 + k)
      (frame pre post ⟨0, 36, List.replicate 44 0⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 20, turn1Word⟩)) := by
  have hb := bb42_boot_to_turn0 (pre ++ [0, 0]) ([0, 0] ++ post)
  obtain ⟨km, hm⟩ := bpss_path_sim bb42_sim51.1 (by simpa [frame] using bpss_turn0_to_turn1 [] [])
  have hmf := framed hm pre post
  have hmid1 : frame (pre ++ [0, 0]) ([0, 0] ++ post) ⟨0, 34, List.replicate 40 0⟩ =
      frame pre post ⟨0, 36, List.replicate 44 0⟩ := by
    simp only [frame, List.length_append, List.length_cons, List.length_nil, List.append_assoc,
               C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  have hmid2 : frame (pre ++ [0, 0]) ([0, 0] ++ post) (encCfgMir bb42Ports ⟨qS0, 18, turn0Word⟩) =
      frame pre post (encCfgMir bb42Ports ⟨qS0, 19, [0] ++ turn0Word ++ [0]⟩) := by
    simp only [frame, encCfgMir, bb42Ports, List.length_append, List.length_cons, List.length_nil,
               List.append_assoc, C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  rw [hmid1, hmid2] at hb
  exact ⟨km, join hb hmf⟩

/-- Post-boot-exit (`step 495 -> Turn 1`) certified `PathAvoidingSlot`: zero boot re-entry, zero `E1` hits! -/
theorem bb42_after_495_to_turn1_avoiding (pre post : W) :
    ∃ k, PathAvoidingSlot bb42 bb42IsCore bb42NotE1 (13 + k)
      (frame pre post ⟨4, 5, [0, 0] ++ boot495Bits ++ [0, 0]⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 20, turn1Word⟩)) := by
  have h1 := bb42_handoff_495_to_508_avoiding (pre ++ [0, 0]) ([0, 0] ++ post)
  have hp1 : Path bpss16Macro 245 ⟨qS0, 19, [0] ++ turn0Word ++ [0]⟩ ⟨qS0, 20, turn1Word⟩ := by
    simpa [frame] using bpss_turn0_to_turn1 [] []
  obtain ⟨km, hm⟩ := bpss_path_sim_avoiding_slot bb42_sim50_avoiding (c := ⟨qS0, 19, [0] ++ turn0Word ++ [0]⟩) (by decide) hp1
  have hmf := framedAvoidingSlot hm pre post
  have hmid1 : frame (pre ++ [0, 0]) ([0, 0] ++ post) ⟨4, 3, boot495Bits⟩ =
      frame pre post ⟨4, 5, [0, 0] ++ boot495Bits ++ [0, 0]⟩ := by
    simp only [frame, List.length_append, List.length_cons, List.length_nil, List.append_assoc,
               C.mk.injEq, true_and, and_true]
    omega
  have hmid2 : frame (pre ++ [0, 0]) ([0, 0] ++ post) (encCfgMir bb42Ports ⟨qS0, 18, turn0Word⟩) =
      frame pre post (encCfgMir bb42Ports ⟨qS0, 19, [0] ++ turn0Word ++ [0]⟩) := by
    simp only [frame, encCfgMir, bb42Ports, List.length_append, List.length_cons, List.length_nil,
               List.append_assoc, C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  rw [hmid1, hmid2] at h1
  exact ⟨km, joinAvoidingSlot h1 hmf⟩

/-- End-to-end infinite-blank-tape milestone from `A@0` in `0^∞` (`List.replicate 188 0`, framed in
    arbitrary `pre, post`) to **Turn 36 (`fuel = 7`, `11,371` lifted macro steps)**:
    100% `#`-free 86-cell left word with untouched `([[[[[` prefix (`> psi_0(Omega_1^^4) >> LVO`)
    and `7` trailing `#` fuel blocks (`#######`)! -/
theorem bb42_to_turn36_fuel7 (pre post : W) :
    ∃ k, Path bb42 (508 + k)
      (frame pre post ⟨0, 180, List.replicate 188 0⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 86, turn36Word⟩)) := by
  have hb := bb42_boot_to_turn0 (pre ++ List.replicate 146 0) ([0, 0] ++ post)
  obtain ⟨km, hm⟩ := bpss_path_sim bb42_sim51.1 (by simpa [frame] using bpss_turn0_to_turn36_fuel7 [] [])
  have hmf := framed hm pre post
  have hmid1 : frame (pre ++ List.replicate 146 0) ([0, 0] ++ post) ⟨0, 34, List.replicate 40 0⟩ =
      frame pre post ⟨0, 180, List.replicate 188 0⟩ := by
    simp only [frame, List.length_append, List.length_replicate, List.append_assoc,
               C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  have hmid2 : frame (pre ++ List.replicate 146 0) ([0, 0] ++ post) (encCfgMir bb42Ports ⟨qS0, 18, turn0Word⟩) =
      frame pre post (encCfgMir bb42Ports ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩) := by
    simp only [frame, encCfgMir, bb42Ports, List.length_append, List.length_cons, List.length_nil,
               List.length_replicate, List.append_assoc, C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  rw [hmid1, hmid2] at hb
  exact ⟨km, join hb hmf⟩

/-- End-to-end infinite-blank-tape canonical high-fuel milestone from `A@0` in `0^∞` (`List.replicate 188 0`,
    framed in arbitrary `pre, post`) to **Turn 36 canonical (`fuel = 10` `##########`, `11,374` lifted macro steps)**:
    exact `#`-free canonical run-length encoding of a 27-node Pair Sequence with `([[[[[` prefix untouched
    (`> psi_0(Omega_1^^4) >> LVO >> Gamma_0 >> phi_4(0)`) and **`10` trailing `#` fuel blocks**! -/
theorem bb42_to_turn36_canonical (pre post : W) :
    ∃ k, Path bb42 (508 + k)
      (frame pre post ⟨0, 180, List.replicate 188 0⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 83, turn36CanonicalWord⟩)) := by
  have hb := bb42_boot_to_turn0 (pre ++ List.replicate 146 0) ([0, 0] ++ post)
  obtain ⟨km, hm⟩ := bpss_path_sim bb42_sim51.1 (by simpa [frame] using bpss_turn0_to_turn36_canonical [] [])
  have hmf := framed hm pre post
  have hmid1 : frame (pre ++ List.replicate 146 0) ([0, 0] ++ post) ⟨0, 34, List.replicate 40 0⟩ =
      frame pre post ⟨0, 180, List.replicate 188 0⟩ := by
    simp only [frame, List.length_append, List.length_replicate, List.append_assoc,
               C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  have hmid2 : frame (pre ++ List.replicate 146 0) ([0, 0] ++ post) (encCfgMir bb42Ports ⟨qS0, 18, turn0Word⟩) =
      frame pre post (encCfgMir bb42Ports ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩) := by
    simp only [frame, encCfgMir, bb42Ports, List.length_append, List.length_cons, List.length_nil,
               List.length_replicate, List.append_assoc, C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  rw [hmid1, hmid2] at hb
  exact ⟨km, join hb hmf⟩

/-- Post-boot-exit (`step 495 -> Turn 36 canonical fuel = 10`) certified `PathAvoidingSlot`:
    proves ZERO boot re-entry (`{0..3}`) AND ZERO dead-slot `E1 = (4, 1)` executions across the
    entire handoff + `11,374`-macro-step trajectory! -/
theorem bb42_after_495_to_turn36_avoiding (pre post : W) :
    ∃ k, PathAvoidingSlot bb42 bb42IsCore bb42NotE1 (13 + k)
      (frame pre post ⟨4, 149, List.replicate 146 0 ++ boot495Bits ++ [0, 0]⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 83, turn36CanonicalWord⟩)) := by
  have h1 := bb42_handoff_495_to_508_avoiding (pre ++ List.replicate 146 0) ([0, 0] ++ post)
  have hp36 : Path bpss16Macro 11374 ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩
      ⟨qS0, 83, turn36CanonicalWord⟩ := by
    simpa [frame] using bpss_turn0_to_turn36_canonical [] []
  obtain ⟨km, hm⟩ := bpss_path_sim_avoiding_slot bb42_sim50_avoiding
    (c := ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩) (by decide) hp36
  have hmf := framedAvoidingSlot hm pre post
  have hmid1 : frame (pre ++ List.replicate 146 0) ([0, 0] ++ post) ⟨4, 3, boot495Bits⟩ =
      frame pre post ⟨4, 149, List.replicate 146 0 ++ boot495Bits ++ [0, 0]⟩ := by
    simp only [frame, List.length_append, List.length_replicate, List.append_assoc,
               C.mk.injEq, true_and, and_true]
    omega
  have hmid2 : frame (pre ++ List.replicate 146 0) ([0, 0] ++ post) (encCfgMir bb42Ports ⟨qS0, 18, turn0Word⟩) =
      frame pre post (encCfgMir bb42Ports ⟨qS0, 19, [0] ++ turn0Word ++ List.replicate 73 0⟩) := by
    simp only [frame, encCfgMir, bb42Ports, List.length_append, List.length_cons, List.length_nil,
               List.length_replicate, List.append_assoc, C.mk.injEq, true_and]
    exact ⟨by omega, by rfl⟩
  rw [hmid1, hmid2] at h1
  exact ⟨km, joinAvoidingSlot h1 hmf⟩

/-- Clean post-warmup milestone theorem (`bb42_to_turn_milestone`): from `0^∞` to Turn 36 canonical
    (`fuel = 10`, exact `#`-free canonical run-length encoding with `([[[[[` prefix untouched, `> psi_0(Omega_1^^4) >> LVO`). -/
theorem bb42_to_turn_milestone (pre post : W) :
    ∃ k, Path BB42_BHO_TNF (508 + k)
      (frame pre post ⟨0, 180, List.replicate 188 0⟩)
      (frame pre post (encCfgMir bb42Ports ⟨qS0, 83, turn36CanonicalWord⟩)) :=
  bb42_to_turn36_canonical pre post

end BB42_Proofs

/-! ## Exhaustive `#print axioms` Audit Across 100% of Public Theorems -/
#print axioms MacroReturn.join
#print axioms MacroReturn.framed
#print axioms MacroReturn.pushR
#print axioms MacroReturn.pushL
#print axioms MacroReturn.fixedL
#print axioms MacroReturn.fixedR
#print axioms MacroReturn.slideR
#print axioms MacroReturn.slideL
#print axioms MacroReturn.wordSlideR
#print axioms MacroReturn.wordSlideL
#print axioms MacroReturn.countSym_append
#print axioms MacroReturn.countSym_reverse
#print axioms MacroReturn.step_to_haltLift
#print axioms MacroReturn.path_to_haltLift
#print axioms MacroReturn.PathAvoiding.toPath
#print axioms MacroReturn.PathAvoiding.start_ok
#print axioms MacroReturn.PathAvoiding.end_ok
#print axioms MacroReturn.joinAvoiding
#print axioms MacroReturn.framedAvoiding
#print axioms MacroReturn.checkCoreClosedExceptSlot_sound
#print axioms MacroReturn.PathAvoidingSlot.toPath
#print axioms MacroReturn.PathAvoidingSlot.toPathAvoiding
#print axioms MacroReturn.PathAvoidingSlot.start_ok
#print axioms MacroReturn.PathAvoidingSlot.end_ok
#print axioms MacroReturn.joinAvoidingSlot
#print axioms MacroReturn.framedAvoidingSlot
#print axioms MacroReturn.pathAvoidingSlot_to_haltLift
#print axioms MacroReturn.stepZ_sound
#print axioms MacroReturn.iterZ2_sound
#print axioms MacroReturn.runZPowers_sound
#print axioms MacroReturn.stepZ_sound_slot
#print axioms MacroReturn.iterZ2_sound_slot
#print axioms MacroReturn.runZPowers_sound_slot
#print axioms BPSSMacro.bpss15Macro_well_formed
#print axioms BPSSMacro.bpss16Macro_well_formed
#print axioms BPSSMacro.bpss16_step_to_bpss15
#print axioms BPSSMacro.bpss16_path_to_bpss15
#print axioms BPSSMacro.bpss15_step_to_bpss16
#print axioms BPSSMacro.encSymMir_length
#print axioms BPSSMacro.encTapeMir_append
#print axioms BPSSMacro.encTapeMir_length
#print axioms BPSSMacro.encCfgMir_frame
#print axioms BPSSMacro.countOnes_encSymMir_ge_two_hash
#print axioms BPSSMacro.countOnes_encTapeMir_ge_two_hash
#print axioms BPSSMacro.countOnes_encTapeMir_ge_hash
#print axioms BPSSMacro.countOnes_encTape_ge_hash
#print axioms BPSSMacro.Simulates50AvoidingSlotMir.toSimulates50Mir
#print axioms BPSSMacro.SimulatesHaltAvoidingSlotMir.toSimulatesHaltMir
#print axioms BPSSMacro.Simulates51AvoidingSlotMir.toSimulates51Mir
#print axioms BPSSMacro.bpss_step_sim
#print axioms BPSSMacro.bpss_path_sim
#print axioms BPSSMacro.bpss_step_sim_avoiding_slot
#print axioms BPSSMacro.bpss_path_sim_avoiding_slot
#print axioms BPSSMacro.bpss_halt_step_sim_avoiding_slot
#print axioms BPSSMacro.bpss_halt_path_sim_avoiding_slot
#print axioms BPSSMacro.bpss_halt_path_sim
#print axioms BPSSMacro.bpss16Delta_sound
#print axioms BPSSMacro.bpss_turn0_to_turn1
#print axioms BPSSMacro.bpss_turn0_to_turn36_fuel7
#print axioms BPSSMacro.bpss_turn0_to_turn36_canonical
#print axioms BPSSMacro.bpss_prehalt_one
#print axioms BPSSMacro.bpss_prehalt_omega
#print axioms BPSSMacro.bpss_prehalt_omega_omega
#print axioms BPSSMacro.bpss_prehalt_eps0
#print axioms BB42_Proofs.validTargets_of_wellFormed
#print axioms BB42_Proofs.bb42_well_formed
#print axioms BB42_Proofs.bb42_starts_1RB
#print axioms BB42_Proofs.bb42_unique_halt
#print axioms BB42_Proofs.bb42_iso_champion
#print axioms BB42_Proofs.bb42_iso_core38
#print axioms BB42_Proofs.bb42_valid_targets
#print axioms BB42_Proofs.bb42_core_closed_except_E1
#print axioms BB42_Proofs.bb42_sim50_avoiding
#print axioms BB42_Proofs.bb42_halt_window
#print axioms BB42_Proofs.bb42_sim_all_avoiding
#print axioms BB42_Proofs.bb42_sim51
#print axioms BB42_Proofs.bb42_fused43_avoiding
#print axioms BB42_Proofs.bb42_halt_lift
#print axioms BB42_Proofs.bb42_halts_one
#print axioms BB42_Proofs.bb42_halts_omega
#print axioms BB42_Proofs.bb42_halts_omega_omega
#print axioms BB42_Proofs.bb42_halts_eps0
#print axioms BB42_Proofs.bb42Delta_sound
#print axioms BB42_Proofs.bb42_boot_495
#print axioms BB42_Proofs.bb42_boot_exit
#print axioms BB42_Proofs.bb42_handoff_495_to_508_avoiding
#print axioms BB42_Proofs.bb42_boot_to_turn0
#print axioms BB42_Proofs.trackFirstSeen_sound
#print axioms BB42_Proofs.bb42_tnf_visits_all_42
#print axioms BB42_Proofs.bb42_to_turn1
#print axioms BB42_Proofs.bb42_after_495_to_turn1_avoiding
#print axioms BB42_Proofs.bb42_to_turn36_fuel7
#print axioms BB42_Proofs.bb42_to_turn36_canonical
#print axioms BB42_Proofs.bb42_after_495_to_turn36_avoiding
#print axioms BB42_Proofs.bb42_to_turn_milestone
