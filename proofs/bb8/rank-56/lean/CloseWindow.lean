-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Windows

namespace BB
open Eight

private def X : W := [true, false]

-- Each instruction appends one transition of m3 to the current path.
-- For a left move the argument is the prefix after popping the left cell.
local macro "moveR" : tactic =>
  `(tactic| refine Reach.trans (Reach.right _ _ _ _ _ _ rfl) ?_)
local macro "moveL" l:term:max : tactic =>
  `(tactic| refine Reach.trans (Reach.left _ _ _ _ _ $l _ rfl) ?_)

-- A 01 → 11 A. Keep the 1 immediately to the left of A explicit,
-- so the terminal A1 move can step back onto it even when j = 0.
private theorem outward (j : Nat) (l r : W) :
    Seg ⟨.A, l ++ I, pow U j ++ true :: r⟩
        ⟨.C, l ++ pow V j, true :: false :: r⟩ := by
  induction j generalizing l with
  | zero =>
    simp only [pow_zero, List.append_nil, List.nil_append]
    moveL l
    exact .refl _
  | succ j ih =>
    rw [pow_front U, pow_front V, List.append_assoc U, ← List.append_assoc l V]
    moveR
    moveR
    rw [List.append_assoc l I [true]]
    exact ih (l ++ V)

-- 11 C 1 → C 110, leaving an additional 10 behind the head.
private theorem backPair (l r : W) :
    Seg ⟨.C, l ++ V, true :: r⟩ ⟨.C, l, true :: (X ++ r)⟩ := by
  rw [show l ++ V = (l ++ I) ++ I from (List.append_assoc l I I).symm]
  moveL (l ++ I)
  moveL l
  moveR
  moveL l
  exact .refl _

private theorem backward (j : Nat) (l r : W) :
    Seg ⟨.C, l ++ pow V j, true :: r⟩
        ⟨.C, l, true :: (pow X j ++ r)⟩ := by
  induction j generalizing r with
  | zero =>
    simp only [pow_zero, List.append_nil, List.nil_append]
    exact .refl _
  | succ j ih =>
    rw [pow_succ V, pow_succ X, ← List.append_assoc l, List.append_assoc (pow X j)]
    exact (backPair (l ++ pow V j) r).trans (ih (X ++ r))

-- The left end of the window turns the returning C into a right-moving E.
private theorem leftTurn (r : W) :
    Seg ⟨.C, V ++ K, true :: r⟩ ⟨.E, pow V 2, X ++ r⟩ := by
  moveL [true, true, false, true]
  moveL [true, true, false]
  moveR
  moveL [true, true, false]
  moveL [true, true]
  moveR
  moveL [true, true]
  moveR
  moveR
  moveL [true, true, true]
  moveR
  moveL [true, true, true]
  moveR
  exact .refl _

-- E 10 → 01 E. On the trailing zero, E writes the final 1 and enters F.
private theorem lastSweep (j : Nat) (l : W) :
    Seg ⟨.E, l, pow X j ++ O⟩ ⟨.F, (l ++ pow U j) ++ I, []⟩ := by
  induction j generalizing l with
  | zero =>
    simp only [pow_zero, List.append_nil, List.nil_append]
    moveR
    exact .refl _
  | succ j ih =>
    rw [pow_front X, pow_front U, List.append_assoc X, ← List.append_assoc l U]
    moveR
    moveR
    rw [List.append_assoc l [false] [true]]
    exact ih (l ++ U)

theorem closeWin : CloseRule := by
  intro j
  moveR
  refine (outward j (V ++ K) []).trans ?_
  refine (backward j (V ++ K) O).trans ?_
  refine (leftTurn (pow X j ++ O)).trans ?_
  have h := lastSweep (j + 1) (pow V 2)
  rw [pow_front X, pow_succ U] at h
  simpa only [List.append_assoc, F, K, U, I, List.cons_append, List.nil_append] using h

end BB
