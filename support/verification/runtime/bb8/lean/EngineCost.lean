import Engine

namespace BB.Engine
open Eight

/-- Binary words in generated traces elaborate to ordinary Boolean list literals. -/
macro:max "bits!" s:str : term => do
  let bits ← s.getString.toList.mapM fun c =>
    match c with
    | '0' => `(false)
    | '1' => `(true)
    | _ => Lean.Macro.throwError "expected a binary word"
  `([$((bits.toArray)),*])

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
  have acts (b : Bool) (l r : W) (ha : (m3 q b).map (fun a => written a l r) = some t) :
      (m3 q b).map (fun a => written a (l ++ p) (r ++ x)) = some (addEnds p x t) := by
    cases hh : m3 q b with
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

theorem Exactly.toSeg {n : Nat} {s t : Site} (h : Exactly n s t) : Seg s t := by
  cases s; cases t
  exact Engine.toSeg (literal n h)

end BB.Engine
