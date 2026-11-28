-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Engine

namespace BB
open Eight
open Engine (Edge)

private def resetPrefix := pow O 7 ++ pow V 2 ++ U ++ I
private def resetSuffix := pow O 3 ++ pow U 2

private theorem resetJoin {a b : Nat} {s t u : Edge}
    (first : Engine.run a s = some t) (second : Engine.run b t = some u) :
    Engine.run (a + b) s = some u := by
  induction a generalizing s with
  | zero =>
    cases first
    simpa only [Nat.zero_add] using second
  | succ a ih =>
    cases hs : Engine.tick s with
    | none => simp [Engine.run, hs] at first
    | some mid =>
      simpa only [Nat.succ_add, Engine.run, hs, Option.bind_some] using
        (ih (s := mid) (by simpa only [Engine.run, hs, Option.bind_some] using first))

-- The left-facing cursor in state D scans the leading one in its left stack.
private theorem resetEntry (l : W) :
    Engine.run 11 ⟨.F, true, (V ++ K).reverse ++ l, pow O 3⟩ =
      some ⟨.D, false, true :: l, resetSuffix⟩ := rfl

-- D1, G1, B0, C1 move two cells left and leave one U on the right.
private theorem resetPair (l r : W) :
    Engine.run 4 ⟨.D, false, true :: (V ++ l), r⟩ =
      some ⟨.D, false, true :: l, U ++ r⟩ := rfl

private theorem resetSweep (n : Nat) (l r : W) :
    Engine.run (4 * n) ⟨.D, false, true :: ((pow V n).reverse ++ l), r⟩ =
      some ⟨.D, false, true :: l, pow U n ++ r⟩ := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h := resetJoin (resetPair ((pow V n).reverse ++ l) r) (ih (U ++ r))
    simpa only [Nat.mul_succ, Nat.add_comm (4 * n) 4, pow_succ, List.reverse_append,
      List.append_assoc, show V.reverse = V from rfl] using h

-- Only resetPrefix and the scanned one are needed. The arbitrary suffix r
-- begins at cell 15, where the fourth return to F ends.
set_option maxRecDepth 4096 in
private theorem resetExit (r : W) :
    Engine.run 121 ⟨.D, false, true :: resetPrefix.reverse, r⟩ =
      some ⟨.F, true, (V ++ pow U 5 ++ K).reverse, r⟩ := rfl

/-- The exact finite-window run, including the case of an empty sweep at m = 1. -/
theorem resetWin_steps (m : Nat) (hm : 1 ≤ m) :
    Engine.run (128 + 4 * m)
      (Engine.edge .F true (pow O 7 ++ pow V 2 ++ U ++ I ++ pow V m ++ K) (pow O 3)) =
      some (Engine.edge .F true (V ++ pow U 5 ++ K) (pow U (m - 1) ++ pow O 3 ++ pow U 2)) := by
  cases m with
  | zero => cases hm
  | succ n =>
    have enter := resetEntry ((pow V n).reverse ++ resetPrefix.reverse)
    have sweep := resetSweep n resetPrefix.reverse resetSuffix
    have leave := resetExit (pow U n ++ resetSuffix)
    have h := resetJoin enter (resetJoin sweep leave)
    have clock : 128 + 4 * (n + 1) = 11 + (4 * n + 121) := by
      rw [Nat.mul_succ, Nat.add_comm (4 * n) 4, Nat.add_comm (4 * n) 121,
        ← Nat.add_assoc, ← Nat.add_assoc]
    simpa only [clock, Engine.edge, pow_succ V n, List.reverse_append, List.append_assoc,
      resetPrefix, resetSuffix, Nat.succ_sub_one] using h

theorem resetWin : ResetRule := by
  intro m hm
  exact Engine.toSeg (Engine.literal _ (resetWin_steps m hm))

end BB
