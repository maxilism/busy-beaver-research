-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Windows

namespace BB
open Eight

private theorem appendAssoc (a b c : W) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons bit _ ih => exact congrArg (List.cons bit) ih

private theorem appendNil (a : W) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons bit _ ih => exact congrArg (List.cons bit) ih

private theorem commutePow (w : W) (m : Nat) : w ++ pow w m = pow w m ++ w := by
  induction m with
  | zero => exact appendNil w
  | succ m ih => exact (appendAssoc w (pow w m) w).symm.trans (congrArg (· ++ w) ih)

/-- Append the cells, listed nearest first, to the untouched prefix. -/
private def leftCells (p : W) : W → W
  | [] => p
  | bit :: bits => leftCells p bits ++ [bit]

private def cells (p : W) (q : Q) (l r : W) : Site := ⟨q, leftCells p l, r⟩

private theorem stepR (p : W) (q q' : Q) (b w : Bool) (l r : W)
    (h : m3 q b = some ⟨w, true, q'⟩) :
    Seg (cells p q l (b :: r)) (cells p q' (w :: l) r) :=
  .right _ _ _ _ _ _ h

private theorem stepL (p : W) (q q' : Q) (b w a : Bool) (l r : W)
    (h : m3 q b = some ⟨w, false, q'⟩) :
    Seg (cells p q (a :: l) (b :: r)) (cells p q' l (a :: w :: r)) :=
  .left _ _ _ _ _ _ _ h

local macro "spill_step" : tactic => `(tactic|
  first
    | refine Reach.trans (stepR _ _ _ _ _ _ _ rfl) ?_
    | refine Reach.trans (stepL _ _ _ _ _ _ _ _ rfl) ?_)

private def prefixWord := U ++ V ++ O
private def suffixWord := pow O 3 ++ pow U 2

private theorem entry (p : W) :
    Seg (F (p ++ (V ++ K)) (pow O 3)) ⟨Q.D, p, true :: suffixWord⟩ := by
  have start : leftCells p [true, true, false, true, true] = p ++ (V ++ K) := by
    simp only [leftCells, appendAssoc]
    rfl
  rw [← start]
  change Seg (cells p .F [true, true, false, true, true] [false, false, false]) _
  iterate 11 spill_step
  exact .refl _

-- D 11|1 → G 1|10 → B 11|0 → C 1|11 → D |101.
private theorem pairStep (p x : W) :
    Seg ⟨Q.D, p ++ V, true :: x⟩ ⟨Q.D, p, true :: (U ++ x)⟩ := by
  rw [← show leftCells p [true, true] = p ++ V from appendAssoc p [true] [true]]
  change Seg (cells p .D [true, true] (true :: x)) _
  iterate 4 spill_step
  exact .refl _

private theorem exitStep (x : W) :
    Seg ⟨Q.D, prefixWord, true :: x⟩ (F (V ++ K) (false :: x)) := by
  change Seg (cells [] .D [false, true, true, true, false] (true :: x)) _
  iterate 18 spill_step
  exact .refl _

-- Each pass crosses the rightmost V. Generalizing the suffix lets the
-- induction hypothesis keep the newly formed U on the right.
private theorem sweep (p : W) (m : Nat) (x : W) :
    Seg ⟨Q.D, p ++ pow V m, true :: x⟩ ⟨Q.D, p, true :: (pow U m ++ x)⟩ := by
  induction m generalizing x with
  | zero =>
    change Seg ⟨Q.D, p ++ [], true :: x⟩ ⟨Q.D, p, true :: x⟩
    rw [appendNil]
    exact .refl _
  | succ m ih =>
    rw [pow_succ, pow_succ, ← appendAssoc p, appendAssoc (pow U m)]
    exact (pairStep (p ++ pow V m) x).trans (ih (U ++ x))

theorem spill : SpillRule := by
  intro m
  have align : U ++ V ++ U ++ I ++ pow V m ++ K = (prefixWord ++ pow V m) ++ (V ++ K) := by
    change ((prefixWord ++ V) ++ pow V m) ++ K = _
    rw [appendAssoc prefixWord V, commutePow, ← appendAssoc prefixWord,
        appendAssoc (prefixWord ++ pow V m)]
  rw [align, appendAssoc (O ++ pow U m), appendAssoc O]
  exact (entry (prefixWord ++ pow V m)).trans
    ((sweep prefixWord m suffixWord).trans (exitStep (pow U m ++ suffixWord)))

end BB
