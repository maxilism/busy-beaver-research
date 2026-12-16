-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Windows

namespace BB
open Eight

-- List moves use a stack with the nearest cell first. Its conversion
-- to reading order appends exactly the cell required by Reach.right.
private def readingOrder : W → W
  | [] => []
  | a :: l => readingOrder l ++ [a]

private def zipper (q : Q) (l r : W) : Site := ⟨q, readingOrder l, r⟩

private theorem moveRight (q q' : Q) (b w : Bool) (l r : W)
    (h : m3 q b = some ⟨w, true, q'⟩) :
    Seg (zipper q l (b :: r)) (zipper q' (w :: l) r) := by
  exact Reach.right q q' b w (readingOrder l) r h

private theorem moveLeft (q q' : Q) (b w a : Bool) (l r : W)
    (h : m3 q b = some ⟨w, false, q'⟩) :
    Seg (zipper q (a :: l) (b :: r)) (zipper q' l (a :: w :: r)) := by
  exact Reach.left q q' b w a (readingOrder l) r h

-- Each application proves its transition-table entry by reduction.
local macro "literalMove" : tactic => `(tactic|
  first
  | refine Reach.trans (moveRight _ _ _ _ _ _ (by rfl)) ?_
  | refine Reach.trans (moveLeft _ _ _ _ _ _ _ (by rfl)) ?_)

theorem shift : ShiftRule := by
  change Seg (zipper .F [true, true, false] [false, true])
    (zipper .F [true, true, false, true, true] [])
  iterate 18 literalMove
  exact Reach.refl _

-- Prove the word equalities by constructor induction to keep their proofs axiom-free.
private theorem appendAssoc (a b c : W) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

private theorem appendNil (a : W) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

private theorem powerFront (w : W) (j : Nat) : pow w (j + 1) = w ++ pow w j := by
  induction j with
  | zero => exact (appendNil w).symm
  | succ j ih =>
    change pow w (j + 1) ++ w = w ++ (pow w j ++ w)
    rw [ih, appendAssoc]

-- Reading-order film for one pair: A p|01x reaches A p11|x.
private theorem turnOut (j : Nat) (l r : W) :
    Seg (zipper .A l (pow U j ++ r)) (zipper .A (pow V j ++ l) r) := by
  induction j generalizing l with
  | zero => exact Reach.refl _
  | succ j ih =>
    rw [powerFront U j, pow_succ V j, appendAssoc, appendAssoc]
    iterate 2 literalMove
    exact ih (V ++ l)

-- C p11|11x reaches C p|1101x, restoring one 01 on the right.
private theorem turnBack (j : Nat) (l r : W) :
    Seg (zipper .C (pow V j ++ l) (V ++ r))
      (zipper .C l (V ++ (pow U j ++ r))) := by
  induction j generalizing r with
  | zero => exact Reach.refl _
  | succ j ih =>
    rw [powerFront V j, pow_succ U j, appendAssoc, appendAssoc]
    iterate 4 literalMove
    exact ih (U ++ r)

theorem turn : TurnRule := by
  intro j
  rw [appendAssoc (O ++ pow U j), appendAssoc O,
      powerFront U (j + 1), powerFront U j]
  change Seg (zipper .F [true, true, false, true, false] (false :: (pow U j ++ [false, false])))
    (zipper .F [true, true, false, true] (U ++ (U ++ pow U j)))
  literalMove
  refine Reach.trans (turnOut j _ [false, false]) ?_
  -- The two terminal zeros turn A around to C scanning 11.
  iterate 2 literalMove
  have back := turnBack j [true, true, true, false, true, false] []
  rw [appendNil (pow U j)] at back
  refine Reach.trans back ?_
  -- C 010111|11x reaches F 1011|0101x with the suffix x untouched.
  iterate 14 literalMove
  exact Reach.refl _

end BB
