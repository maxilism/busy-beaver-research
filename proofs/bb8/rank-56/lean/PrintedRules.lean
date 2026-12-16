-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import PrintedTerminal

namespace BB.PrintedClock
open Eight BB.PrintedEngine

theorem prepExtras (p : W) (a t j s : Nat) (ha : 1 ≤ a) :
    let d := 2*t+3
    let m := j+s+4
    Motion ((24+6*d+6*j)+(21+6*(j+2+s))+22*m+((24+4*m)+22*m)*t)
      (F (p ++ pow U a ++ pow V d ++ K) (O ++ pow U j ++ O ++ O ++ pow U s))
      (F (p ++ pow U (a-1) ++ V ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (d-3))) := by
  dsimp only
  let d := 2*t+3
  let m := j+s+4
  let q := j+2+s
  let l := p ++ pow U (a-1) ++ V
  let u := pow U (2*t+1)
  have lastU : pow U a = pow U (a-1) ++ U := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have leftRun : pow U d = u ++ pow U 2 := pow_add U (2*t+1) 2
  have refl := fixedWindow (stepsReflect d j (by dsimp [d]; omega)) (p ++ pow U (a-1)) (pow U s)
  have prior := refl.trans (zeros _ _ 5)
  have rightRun : pow U q = pow U (j+2) ++ pow U s := pow_add _ _ _
  have shifts : q+2 = m := by dsimp [q,m]; omega
  have five : pow O 5 = O ++ O ++ pow O 3 := rfl
  have tr := fixedWindow (stepsTurn q) (l ++ u) (pow O 3)
  have sh := shiftTime (l ++ u ++ I) (pow O 3) m
  have rest := pairs l [] m t
  simp only [shifts,rightRun,l,u,m,q, leftRun,five,List.append_assoc,List.append_nil] at prior tr sh rest
  have all := ((prior.trans tr).trans sh).trans rest
  simpa only [lastU,l,u,m,d,Nat.add_sub_cancel,Nat.add_zero,List.append_assoc] using all

theorem motionCount {s t : Site} {n m : Nat} (h : Motion n s t) (eqn : n=m) : Motion m s t := eqn ▸ h

def finishCost (m b : Nat) :=
  (33+4*m)+(24+6*1+6*m)+(24+6*1+6*(m+2))+(22+8*(m+4))+22*(b+1)

private theorem finishPrint (p : W) (m b : Nat) :
    Motion (finishCost m b)
      (F (p ++ pow U 3 ++ V ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U b))
      (F (p ++ T ++ pow U (m+4) ++ pow V (b+1) ++ K) []) := by
  have h₁ := fixedWindow (stepsSpill m) (p ++ pow U 2) (pow U b)
  have h₂ := fixedWindow (stepsReflect 1 m (by decide)) (p ++ U) (O ++ pow U 2 ++ pow U b)
  have h₃ := fixedWindow (stepsReflect 1 (m+2) (by decide)) p (I ++ U ++ pow U b)
  have h₄ := fixedWindow (stepsClose (m+4)) p (U ++ pow U b)
  have h₅ := shiftTime (p ++ T ++ pow U (m+4)) [] (b+1)
  rw [pow_front U b] at h₅
  simp only [List.append_assoc,List.nil_append,List.append_nil] at h₁ h₂ h₃ h₄ h₅ ⊢
  exact (((h₁.trans h₂).trans h₃).trans h₄).trans h₅

def rewriteCost (u x : Nat) := 96*x^2+208*u*x+560*x+184*u+440
def changeCost (u x : Nat) := 96*x^2+416*u*x+1520*x+244*u+933

theorem raiseExact (p : W) (u x : Nat) :
    Motion (rewriteCost u x) (F (p++D++pow T (u+1)++pow D x++V++K) [])
      (F (p++T++pow D (2*x+2)++pow T u++V++K) []) := by
  have h := peelTime (p ++ D ++ pow T (u+1)) (4*x)
  have hp := (h.trans (pad _ _)).trans (pad _ _)
  have g := prepPrint p 4 u (8*x) (by decide)
  have f := finishPrint p (8*x+4) (2*u)
  have vRun : pow V (2*u+3) = pow T (u+1) ++ V := by rw [pow_T_V,show 2*(u+1)+1=2*u+3 by omega]
  have ru : pow U (8*x+4+4) = pow D (2*x+2) := by rw [BB.pow_D]; congr 1; omega
  dsimp only at g
  simp only [List.append_assoc, vRun,show 2*(4*x)=8*x by omega,ru,
    D,Nat.add_sub_cancel,Nat.add_zero,show pow V (2*u+1)=pow T u++V from (pow_T_V _).symm] at hp g f ⊢
  have all := (hp.trans g).trans f
  have cost : 6*(4*x*(4*x))+24*(4*x)+prepCost u (8*x)+finishCost (8*x+4) (2*u) =
    rewriteCost u x := by unfold prepCost finishCost rewriteCost; grind
  rw [cost] at all
  rw [pow_pow U 4 x]
  exact all

private theorem leftZeros (l r : W) (i : Nat) : Motion 0 (F l r) (F (pow O i ++ l) r) := by
  induction i with
  | zero => intro p; exact ⟨p,by simp [Eight.run]⟩
  | succ i ih =>
    intro p
    obtain ⟨q,e⟩ := ih p
    exact ⟨q,by rw [pow_front, List.append_assoc]; exact e.trans (encode_padL .F _ r q).symm⟩

theorem feedbackExact (u x : Nat) :
    Motion (changeCost u x) (F (V++U++pow T (u+1)++pow D x++V++K) [])
      (F (V++U++T++pow U (2*(u+1)+8)++pow T (4*x)++V++K) []) := by
  let m := 8*x+4
  have pe := peelTime (V++U++pow T (u+1)) (4*x)
  have p1 := (pe.trans (pad _ _)).trans (pad _ _)
  have p2 := prepPrint V 1 u (8*x) (by decide)
  have p3 := leftZeros (pow V 2 ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (2*u)) 7
  have p4 := fixedWindow (stepsReset m (by dsimp [m]; omega)) [] (pow U (2*u))
  have p5 := shiftTime (V++pow U 5) (pow O 3 ++ pow U (2*(u+1))) (m-1)
  have p6 := prepExtras V 5 (4*x) 0 (2*(u+1)) (by decide)
  have p7 := finishPrint (V++U) (2*(u+1)+4) (2*(4*x))
  dsimp only at p2 p6
  have vRun : pow V (2*u+3) = pow T (u+1) ++ V := by rw [pow_T_V,show 2*(u+1)+1=2*u+3 by omega]
  have joinU : pow U 2 ++ pow U (2*u) = pow U (2*(u+1)) := by
    rw [←pow_add,show 2+2*u=2*(u+1) by omega]
  have v2 : pow V (2*(4*x)+1) = pow T (4*x) ++ V := (pow_T_V _).symm
  have odd : m-1 = 2*(4*x)+3 := by dsimp [m]; omega
  simp only [vRun,show pow V 2 = V++V by rfl,show 2*(4*x)=8*x by omega,
    show pow U (5-1) = U++pow U 3 by rfl,show pow U 1 = U by rfl,Nat.sub_self,Nat.add_sub_cancel,
    odd,pow_zero,Nat.zero_add,List.append_assoc,joinU,List.append_nil,List.nil_append,
    show pow O 3 = O++O++O by rfl] at p1 p2 p3 p4 p5 p6 p7 ⊢
  have all := ((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7)
  simp only [m,changeCost,prepCost,finishCost, Nat.add_zero] at all ⊢
  simp only [pow_D,show pow V (8*x+1)=pow T (4*x)++V by rw [pow_T_V,show 2*(4*x)=8*x by omega],
    show 2*(u+1)+4+4=2*(u+1)+8 by omega,List.append_assoc] at all ⊢
  apply motionCount all
  clear p1 p2 p3 p4 p5 p6 p7 pe all
  grind

#print axioms raiseExact
#print axioms feedbackExact
end BB.PrintedClock
