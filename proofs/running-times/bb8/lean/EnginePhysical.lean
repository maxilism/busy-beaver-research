import EngineCost
import Semantics

namespace BB.Engine
open Eight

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
    Eight.step m3 (tape s i) = tape t i := by
  have act (q : Q) (d b : Bool) (l r : W)
      (h : (m3 q b).map (fun a => written a l r) = some t) :
      Eight.step m3 (tape (readAt q d b l r) i) = tape t i := by
    cases ha : m3 q b with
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
    Eight.run m3 n (tape s i) = tape t i := by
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
M3 moves and the endpoint head displacement on the ordinary two-way tape. -/
theorem Exactly.physical {n : Nat} {s t : Site} (h : Exactly n s t) (p : Int) :
    Eight.run m3 n (BB.encode s p) =
      BB.encode t (p - s.l.length + t.l.length) := by
  have same := physicalRun (p - s.l.length) h
  rw [tapeRight, tapeRight, Int.sub_add_cancel] at same
  exact same

/-- Either exterior can be supplied before applying `Exactly.physical`. -/
theorem Exactly.frame {n : Nat} {s t : Site} (h : Exactly n s t) (p x : W) :
    Exactly n ⟨s.q, p ++ s.l, s.r ++ x⟩ ⟨t.q, p ++ t.l, t.r ++ x⟩ := Steps.frame p x h

#print axioms Exactly.physical
end BB.Engine
