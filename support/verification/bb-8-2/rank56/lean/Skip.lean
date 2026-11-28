-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Windows

namespace BB
open Eight

/-- A finite stack of cells to the left of the head, nearest first, above an
    arbitrary prefix in reading order. -/
private def skipLeft (p : W) : W → W
  | [] => p
  | a :: l => skipLeft p l ++ [a]

private abbrev skipSite (q : Q) (p l r t : W) : Site :=
  ⟨q, skipLeft p l, r ++ t⟩

private theorem skipRight (p t l r : W) (q q' : Q) (b w : Bool)
    (h : m3 q b = some ⟨w, true, q'⟩) :
    Seg (skipSite q p l (b :: r) t) (skipSite q' p (w :: l) r t) :=
  Reach.right q q' b w _ _ h

private theorem skipLeftStep (p t l r : W) (q q' : Q) (a b w : Bool)
    (h : m3 q b = some ⟨w, false, q'⟩) :
    Seg (skipSite q p (a :: l) (b :: r) t) (skipSite q' p l (a :: w :: r) t) :=
  Reach.left q q' b w a _ _ h

local macro "skipStep" : tactic => `(tactic|
  first
  | refine Reach.trans (skipRight _ _ _ _ _ _ _ _ rfl) ?_
  | refine Reach.trans (skipLeftStep _ _ _ _ _ _ _ _ _ rfl) ?_)

/-- Eleven entry moves expose the first one to be scanned in state D. -/
theorem skipEntry (p : W) :
    Seg (F (p ++ V ++ K) (pow O 3)) ⟨.D, p, I ++ pow O 3 ++ pow U 2⟩ := by
  have h : Seg
      (skipSite .F p [true,true,false,true,true] [false,false,false] [])
      (skipSite .D p [] [true,false,false,false,false,true,false,true] []) := by
    iterate 11 skipStep
    exact Reach.refl _
  simpa [skipSite, skipLeft, F, V, K, I, O, U, pow, List.append_assoc] using h

/-- D1, G1, B0, C1 consume one pair on the left and insert 01 after the
    scanned one. The words outside these three cells are arbitrary. -/
private theorem skipPair (p r : W) :
    Seg (⟨.D, p ++ V, true :: r⟩ : Site) ⟨.D, p, true :: (U ++ r)⟩ := by
  have h : Seg (skipSite .D p [true,true] [true] r)
      (skipSite .D p [] [true,false,true] r) := by
    iterate 4 skipStep
    exact Reach.refl _
  simpa [skipSite, skipLeft, V, U, List.append_assoc] using h

theorem skipSweep (m : Nat) (p r : W) :
    Seg (⟨.D, p ++ pow V m, true :: r⟩ : Site)
        ⟨.D, p, true :: (pow U m ++ r)⟩ := by
  induction m generalizing r with
  | zero =>
    simpa only [pow_zero, List.append_nil, List.nil_append] using
      (Reach.refl (bl := false) (br := false) (⟨.D, p, true :: r⟩ : Site))
  | succ m ih =>
    have h := Reach.trans (skipPair (p ++ pow V m) r) (ih (U ++ r))
    simpa only [pow_succ, List.append_assoc] using h

/-- The left boundary word 010 turns the sweep around and restores F. -/
private theorem skipExit (r : W) :
    Seg (⟨.D, [false,true,false], true :: r⟩ : Site) (F (I ++ K) r) := by
  have h : Seg (skipSite .D [] [false,true,false] [true] r)
      (skipSite .F [] [true,true,false,true] [] r) := by
    iterate 9 skipStep
    exact Reach.refl _
  exact h

theorem skip : SkipRule := by
  intro m
  let p : W := [false,true,false]
  let r := pow O 3 ++ pow U 2
  have enter := skipEntry (p ++ pow V m)
  have sweep := skipSweep m p r
  have done := skipExit (pow U m ++ r)
  have h := Reach.trans enter (Reach.trans sweep done)
  have hv : pow V m ++ V = V ++ pow V m :=
    (pow_succ V m).symm.trans (pow_front V m)
  have leftWord : pow U 2 ++ I ++ pow V m ++ K = (p ++ pow V m) ++ V ++ K := by
    rw [List.append_assoc p (pow V m) V, hv]
    rfl
  rw [leftWord]
  simpa only [r, List.append_assoc] using h

end BB
