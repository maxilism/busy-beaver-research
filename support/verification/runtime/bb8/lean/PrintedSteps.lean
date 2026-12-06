-- Adapted from the rank-56 release. Copyright 2026 maxilism.
-- SPDX-License-Identifier: CC-BY-4.0
-- Uses the oriented cursor of the released BB.Engine and its finite-window proof.
import EngineCost
import Semantics
import Record

namespace BB.PrintedEngine
open Eight
open BB.Engine (Edge edge written readAt rotateAppend)
def tick (c : Edge) : Option Edge :=
  match c with
  | ⟨q, true, l, b :: r⟩ | ⟨q, false, b :: l, r⟩ =>
    (Record.machine q b).map fun a => written a l r
  | _ => none

def run : Nat → Edge → Option Edge
  | 0, c => some c
  | n+1, c => (tick c).bind (run n)

/-- A finite run of a specified length in the oriented representation. -/
abbrev Steps (n : Nat) (s t : Edge) := run n s = some t

namespace Steps

theorem changeCount (h : Steps n s t) (eqn : n = m) : Steps m s t := eqn ▸ h

theorem join (h : Steps a s t) (k : Steps b t u) : Steps (a + b) s u := by
  induction a generalizing s with
  | zero => cases h; simpa [Nat.zero_add] using k
  | succ a ih =>
    cases ht : tick s with
    | none => simp [Steps, run, ht] at h
    | some v =>
      simpa only [Steps, Nat.succ_add, run, ht, Option.bind_some] using
        ih (s := v) (by simpa only [Steps, run, ht, Option.bind_some] using h)

/-- Extend both stacks on their far ends. -/
private def addEnds (p x : W) (s : Edge) : Edge :=
  ⟨s.q, s.right, s.ls ++ p, s.rs ++ x⟩

private theorem tickEnds (p x : W) (h : tick s = some t) :
    tick (addEnds p x s) = some (addEnds p x t) := by
  rcases s with ⟨q, d, l, r⟩
  have acts (b : Bool) (l r : W) (ha : (Record.machine q b).map (fun a => written a l r) = some t) :
      (Record.machine q b).map (fun a => written a (l ++ p) (r ++ x)) = some (addEnds p x t) := by
    cases hh : Record.machine q b with
    | none => simp [hh] at ha
    | some a =>
      simp [hh] at ha
      subst t
      cases a with | mk w dir next => cases dir <;> rfl
  cases d
  · cases l with
    | nil => contradiction
    | cons b l => exact acts b l r h
  · cases r with
    | nil => contradiction
    | cons b r => exact acts b l r h

private theorem withEnds (p x : W) (h : Steps n s t) :
    Steps n (addEnds p x s) (addEnds p x t) := by
  induction n generalizing s with
  | zero => cases h; rfl
  | succ n ih =>
    cases ht : tick s with
    | none => simp [Steps, run, ht] at h
    | some v =>
      simpa only [Steps, run, tickEnds p x ht, Option.bind_some] using
        ih (s := v) (by simpa only [Steps, run, ht, Option.bind_some] using h)

theorem frame (p x : W) (h : Steps n (edge q d l r) (edge q' d' l' r')) :
    Steps n (edge q d (p ++ l) (r ++ x)) (edge q' d' (p ++ l') (r' ++ x)) := by
  simpa only [edge, addEnds, List.reverse_append] using withEnds p.reverse x h

theorem sweepR (q : Q) (u v : W) (step : Steps k (edge q true [] u) (edge q true v [])) (n : Nat) :
    Steps (k * n) (edge q true [] (pow u n)) (edge q true (pow v n) []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact join (by simpa using frame [] u ih)
               (by simpa using frame (pow v n) [] step)

theorem sweepL (q : Q) (u v : W) (step : Steps k (edge q false u []) (edge q false [] v)) (n : Nat) :
    Steps (k * n) (edge q false (pow u n) []) (edge q false [] (pow v n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, Nat.add_comm]
    exact join (by simpa using frame (pow u n) [] step)
               (by simpa using frame [] v ih)

end Steps

/-- Exact move count between ordinary window endpoints. -/
def Exactly (n : Nat) (s t : Site) :=
  Steps n (edge s.q true s.l s.r) (edge t.q true t.l t.r)

/-- Interpret an oriented window with its left endpoint at absolute coordinate
`origin` and blanks outside the window. -/
private def tape (e : Edge) (origin : Int) : Cfg :=
  if e.right then
    ⟨e.q, origin + e.ls.length, trim e.ls, e.rs.headD false, trim (e.rs.drop 1)⟩
  else
    ⟨e.q, origin + e.ls.length - 1, trim (e.ls.drop 1), e.ls.headD false, trim e.rs⟩

private theorem headTrim (w : W) : (trim w).headD false = w.headD false := by
  cases w with
  | nil => rfl
  | cons a w => unfold trim; cases a <;> cases trim w <;> rfl

private theorem dropTrim (w : W) : (trim w).drop 1 = trim (w.drop 1) := by
  cases w with
  | nil => rfl
  | cons a w =>
    change (pushCell a (trim w)).drop 1 = trim w
    cases a <;> cases trim w <;> rfl

private theorem tapeRead (q : Q) (d b : Bool) (l r : W) (i : Int) :
    tape (readAt q d b l r) i = ⟨q, i+l.length, trim l, b, trim r⟩ := by
  cases d <;> simp [tape, readAt, ← Int.add_assoc]

private theorem tapeWrite (q : Q) (b : Bool) (l r : W) (a : Action) (i : Int) :
    exec a ⟨q, i+l.length, trim l, b, trim r⟩ = tape (written a l r) i := by
  rcases a with ⟨w, dir, q'⟩
  cases dir <;> simp [exec, tape, written, trim, Int.add_assoc]
  · exact ⟨by simpa using dropTrim l, by simpa using headTrim l⟩
  · exact ⟨by simpa using headTrim r, by simpa using dropTrim r⟩

private theorem physicalTick (i : Int) (h : tick s = some t) :
    Eight.step Record.machine (tape s i) = tape t i := by
  have act (q : Q) (d b : Bool) (l r : W)
      (h : (Record.machine q b).map (fun a => written a l r) = some t) :
      Eight.step Record.machine (tape (readAt q d b l r) i) = tape t i := by
    cases ha : Record.machine q b with
    | none => simp [ha] at h
    | some a =>
      simp [ha] at h
      subst t
      rw [tapeRead]
      simpa [Eight.step, ha] using tapeWrite q b l r a i
  rcases s with ⟨q, d, l, r⟩
  cases d
  · cases l with
    | nil => contradiction
    | cons b l => exact act q false b l r h
  · cases r with
    | nil => contradiction
    | cons b r => exact act q true b l r h

private theorem physicalRun (i : Int) (h : Steps n s t) :
    Eight.run Record.machine n (tape s i) = tape t i := by
  induction n generalizing s with
  | zero => cases h; rfl
  | succ n ih =>
    cases ht : tick s with
    | none => simp [Steps, run, ht] at h
    | some u =>
      rw [Eight.run, physicalTick i ht]
      exact ih (by simpa only [Steps, run, ht, Option.bind_some] using h)

private theorem tapeRight (s : Site) (i : Int) :
    tape (edge s.q true s.l s.r) i = BB.encode s (i + s.l.length) := by
  simp [tape, edge, BB.encode]

/-- An exact count in the finite interpreter gives the same count of physical
printed-table moves and the endpoint head displacement on the ordinary two-way tape. -/
theorem Exactly.physical {n : Nat} {s t : Site} (h : Exactly n s t) (p : Int) :
    Eight.run Record.machine n (BB.encode s p) =
      BB.encode t (p - s.l.length + t.l.length) := by
  have same := physicalRun (p - s.l.length) h
  rw [tapeRight, tapeRight, Int.sub_add_cancel] at same
  exact same

/-- Either exterior can be supplied before applying `Exactly.physical`. -/
theorem Exactly.frame {n : Nat} {s t : Site} (h : Exactly n s t) (p x : W) :
    Exactly n ⟨s.q, p ++ s.l, s.r ++ x⟩ ⟨t.q, p ++ t.l, t.r ++ x⟩ := Steps.frame p x h


end BB.PrintedEngine
