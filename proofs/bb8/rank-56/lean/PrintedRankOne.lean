-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import PrintedWindows
import Raise
namespace BB.PrintedClock
open Eight BB.PrintedEngine

/-- A duration counted by the printed eight-state transition table, at any head coordinate. -/
def Motion (n : Nat) (s t : Site) : Prop :=
  ∀ p : Int, ∃ p', Eight.run Record.machine n (BB.encode s p) = BB.encode t p'

theorem Motion.trans {s t u : Site} (h : Motion n s t) (g : Motion m t u) : Motion (n+m) s u := by
  intro p
  obtain ⟨p', hp⟩ := h p
  obtain ⟨p'', hp'⟩ := g p'
  exact ⟨p'', by rw [Eight.run_add, hp, hp']⟩

theorem fixedWindow {n : Nat} {l r l' r' : W}
    (h : Exactly n (F l r) (F l' r')) (a b : W) :
    Motion n (F (a ++ l) (r ++ b)) (F (a ++ l') (r' ++ b)) := by
  intro p
  exact ⟨_, (Exactly.frame h a b).physical p⟩

theorem pad (l r : W) : Motion 0 (F l r) (F l (r ++ O)) := by
  intro p
  exact ⟨p, (BB.encode_padR .F l r p).symm⟩

theorem peelTime (a : W) (n : Nat) :
    Motion (6*(n*n)+24*n) (F (a ++ pow U n ++ V ++ K) [])
        (F (a ++ V ++ K) (O ++ pow U (2*n))) := by
  induction n generalizing a with
  | zero =>
    simpa [pow_zero] using pad (a ++ V ++ K) []
  | succ n ih =>
    have h := ih (a ++ U)
    have h' := h.trans (pad _ _)
    have h'' := h'.trans (pad _ _)
    have f := fixedWindow (stepsReflect 1 (2*n) (by decide)) a []
    simp only [List.append_nil,List.append_assoc] at h'' f
    have g := h''.trans f
    have e : 6*((n+1)*(n+1))+24*(n+1) =
      6*(n*n)+24*n+0+0+(24+6*1+6*(2*n)) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    rw [e,pow_front U n,show 2*(n+1) = 2*n+2 by omega]
    simpa only [show pow U 1 ++ I = K by rfl,List.append_assoc,show U ++ I = K by rfl] using g

theorem shiftTime (a b : W) (n : Nat) :
    Motion (22*n) (F (a ++ K) (pow U n ++ b)) (F (a ++ pow V n ++ K) b) := by
  induction n generalizing b with
  | zero =>
    intro p
    exact ⟨p, by simp [pow_zero,Eight.run]⟩
  | succ n ih =>
    have h := ih (U ++ b)
    have g := fixedWindow stepsShift (a ++ pow V n) b
    simp only [List.append_assoc,List.nil_append] at h g
    rw [Nat.mul_succ,pow_succ,pow_succ]
    simpa only [List.append_assoc] using h.trans g

private theorem padN (a b : W) (n : Nat) : Motion 0 (F a b) (F a (b ++ pow O n)) := by
  induction n with
  | zero => intro i; exact ⟨i, by simp [Eight.run]⟩
  | succ n ih => simpa only [pow_succ,List.append_assoc] using ih.trans (pad _ _)

private theorem preparationOne (p : W) (j : Nat) :
    Motion ((24+6*3+6*j)+0+(21+6*(j+2))+22*(j+4))
     (F (p ++ D ++ pow V 3 ++ K) (O ++ pow U j ++ O ++ O))
     (F (p ++ pow U 3 ++ V ++ U ++ I ++ pow V (j+4) ++ K) (pow O 3)) := by
  have f := fixedWindow (stepsReflect 3 j (by decide)) (p ++ pow U 3) []
  have g := f.trans (padN _ _ 5)
  have h := fixedWindow (stepsTurn (j+2)) (p ++ pow U 3 ++ V ++ U) (pow O 3)
  have i := shiftTime (p ++ pow U 3 ++ V ++ U ++ I) (pow O 3) (j+4)
  simp only [List.append_assoc,List.append_nil,
    show pow U 3 = U ++ pow U 2 by rfl,show pow O 5 = O ++ O ++ pow O 3 by rfl,
    show j+2+2=j+4 by omega] at g h i ⊢
  simpa only [D,show pow U 4 = U ++ pow U 2 ++ U by rfl,List.append_assoc] using (g.trans h).trans i

private theorem finishOne (p : W) (m : Nat) :
    Motion ((33+4*m)+(24+6*1+6*m)+(24+6*1+6*(m+2))+(22+8*(m+4))+22*1)
      (F (p ++ pow U 3 ++ V ++ U ++ I ++ pow V m ++ K) (pow O 3))
      (F (p ++ T ++ pow U (m+4) ++ V ++ K) []) := by
  have h1 := fixedWindow (stepsSpill m) (p ++ pow U 2) []
  have h2 := fixedWindow (stepsReflect 1 m (by decide)) (p ++ U) (O ++ pow U 2)
  have h3 := fixedWindow (stepsReflect 1 (m+2) (by decide)) p (I ++ U)
  have h4 := fixedWindow (stepsClose (m+4)) p U
  have h5 := shiftTime (p ++ T ++ pow U (m+4)) [] 1
  simp only [List.append_assoc,List.nil_append,List.append_nil] at h1 h2 h3 h4 h5 ⊢
  exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- Exact duration of one final rank-one rewrite on the published eight-state table. -/
theorem rankOneExact (p : W) (x : Nat) (pos : Int) :
    ∃ pos', Eight.run Record.standard (96*x^2+560*x+440)
      (Record.relabel (BB.encode (F (p ++ D ++ pow T 1 ++ pow D x ++ V ++ K) []) pos)) =
      Record.relabel (BB.encode (F (p ++ T ++ pow D (2*x+2) ++ V ++ K) []) pos') := by
  have h := peelTime (p ++ D ++ T) (4*x)
  have hp := (h.trans (pad _ _)).trans (pad _ _)
  have g := preparationOne p (8*x)
  have f := finishOne p (8*x+4)
  have ru : pow U (8*x+4+4) = pow D (2*x+2) := by rw [BB.pow_D]; congr 1; omega
  simp only [List.append_assoc,show pow V 3 = T ++ V by rfl,show 2*(4*x)=8*x by omega,ru] at hp g f
  obtain ⟨p',eqn⟩ := ((hp.trans g).trans f) pos
  refine ⟨p',?_⟩
  rw [Record.swap_run]
  apply congrArg Record.relabel
  have sq : 6*((4*x)*(4*x)) = 96*x^2 := by
    rw [Nat.pow_two,show 96=6*(4*4) by decide]; ac_rfl
  simp only [sq] at eqn
  simp only [BB.pow_D,show pow T 1 = T by rfl,List.append_assoc] at eqn ⊢
  refine Eq.trans ?_ eqn
  congr 1
  omega

#print axioms rankOneExact
end BB.PrintedClock
