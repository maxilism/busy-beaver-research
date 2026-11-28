-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Frames

namespace BB
open Eight

-- For closed windows, dropLast computes the prefix required by Reach.left.
private theorem leftFrom (q q' : Q) (b w a : Bool) (l r : W)
    (split : l = l.dropLast ++ [a]) (act : m3 q b = some ⟨w, false, q'⟩) :
    Seg ⟨q, l, b :: r⟩ ⟨q', l.dropLast, a :: w :: r⟩ := by
  simpa only [← split] using
    (Reach.left (bl := false) (br := false) q q' b w a l.dropLast r act)

local macro "film" n:num : tactic => `(tactic|
  (iterate $n
     first
     | refine Reach.trans (Reach.right _ _ _ _ _ _ rfl) ?_
     | refine Reach.trans (leftFrom _ _ _ _ _ _ _ rfl rfl) ?_
   exact Reach.refl _))

-- A crosses 01 to the right and writes 11.
private theorem sweepA (n : Nat) (l r : W) :
    Seg ⟨.A, l, pow U n ++ r⟩ ⟨.A, l ++ pow V n, r⟩ := by
  induction n generalizing l with
  | zero => simp only [pow_zero, List.nil_append, List.append_nil]; exact .refl _
  | succ n ih =>
    have pair : Seg ⟨.A, [], U⟩ ⟨.A, V, []⟩ := by film 2
    have h := (frame l (pow U n ++ r) pair).trans (ih (l ++ V))
    simpa only [pre, post, pow_front U n, pow_front V n, List.nil_append,
      List.append_nil, List.append_assoc] using h

-- On 111 B 0, the states C,D,G,B leave 1 B 001.
private theorem sweepB (n : Nat) (l r : W) :
    Seg ⟨.B, (l ++ pow V n) ++ I, O ++ r⟩
        ⟨.B, l ++ I, O ++ (pow U n ++ r)⟩ := by
  induction n generalizing r with
  | zero => simp only [pow_zero, List.nil_append, List.append_nil]; exact .refl _
  | succ n ih =>
    have pair : Seg ⟨.B, V ++ I, O⟩ ⟨.B, I, O ++ U⟩ := by film 4
    have h := (frame (l ++ pow V n) r pair).trans (ih (U ++ r))
    simpa only [pre, post, pow_succ, List.append_assoc] using h

-- E crosses 10 to the right and writes 01 while retaining the leading 1.
private theorem sweepE (n : Nat) (l r : W) :
    Seg ⟨.E, l, I ++ (pow U n ++ r)⟩ ⟨.E, l ++ pow U n, I ++ r⟩ := by
  induction n generalizing l with
  | zero => simp only [pow_zero, List.nil_append, List.append_nil]; exact .refl _
  | succ n ih =>
    have pair : Seg ⟨.E, [], I ++ U⟩ ⟨.E, U, I⟩ := by film 2
    have h := (frame l (pow U n ++ r) pair).trans (ih (l ++ U))
    simpa only [pre, post, pow_front U n, List.nil_append, List.append_nil,
      List.append_assoc] using h

-- F and A write the end bits around the first pair of sweeps.
private theorem rightWing (j : Nat) (l : W) :
    Seg (F l (O ++ pow U j ++ O ++ O)) ⟨.B, (l ++ I) ++ I, O ++ pow U j⟩ := by
  have enter := Reach.right (bl := false) (br := false) .F .A false true
    l (pow U j ++ [false, false]) rfl
  have out := sweepA j (l ++ I) [false, false]
  have turn := Reach.right (bl := false) (br := false) .A .B false true
    ((l ++ I) ++ pow V j) [false] rfl
  have back := sweepB j (l ++ I) []
  simp only [List.append_nil] at back
  simpa only [F, O, List.append_assoc, List.cons_append, List.nil_append] using
    enter.trans (out.trans (turn.trans back))

private theorem commuteOne (n : Nat) : I ++ pow V n = pow V n ++ I := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ← List.append_assoc, ih, List.append_assoc, List.append_assoc]
    rfl

/-- Reflect the positive block of V pairs and extend the right block by two U pairs. -/
theorem reflect : ReflectRule := by
  intro b j hb
  cases b with
  | zero => contradiction
  | succ n =>
    let p := O ++ pow V n
    let r := pow O 3 ++ pow U (j+2)
    have input : U ++ pow V (n+1) ++ K = p ++ I ++ V ++ K := by
      have h := congrArg (fun w : W => O ++ w ++ V ++ K) (commuteOne n)
      simpa only [p, show U = O ++ I from rfl, pow_succ, List.append_assoc] using h
    rw [input]
    refine (rightWing j (p ++ I ++ V ++ K)).trans ?_

    -- Cross the zero in K and enter the second B sweep. This uses one V
    -- to the left of K, the reason for the positive guard in ReflectRule.
    have cross : Seg ⟨.B, I ++ V ++ K ++ I ++ I, O⟩
        ⟨.B, I, O ++ pow O 3 ++ U ++ U⟩ := by film 11
    have middle : Seg ⟨.B, ((p ++ I ++ V ++ K) ++ I) ++ I, O ++ pow U j⟩
        ⟨.B, p ++ I, O ++ r⟩ := by
      simpa only [pre, post, r, pow_front U (j+1), pow_front U j,
        List.append_assoc] using frame p (pow U j) cross
    refine middle.trans ((sweepB n O r).trans ?_)

    -- At the left edge B turns into E, preserving the entire suffix.
    have pivot : Seg ⟨.B, U, O⟩ ⟨.E, V, I⟩ := by film 10
    refine (frameR (pow U n ++ r) pivot).trans ((sweepE n V r).trans ?_)

    -- E1, C0, E0 complete the final U and return to F.
    have exit : Seg ⟨.E, [], I ++ pow O 3⟩ (F (U ++ I) O) := by film 3
    simpa only [r, pre, post, F, List.append_nil, pow_succ U n, List.append_assoc]
      using frame (V ++ pow U n) (pow U (j+2)) exit

end BB
