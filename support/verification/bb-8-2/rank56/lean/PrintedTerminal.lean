-- Preparation and terminal tape layouts follow BB.Prepare and BB.HaltWindow.
-- Copyright 2026 maxilism, SPDX-License-Identifier: CC-BY-4.0.
import PrintedRankOne
import Conclusion

namespace BB.PrintedClock
open Eight BB.PrintedEngine

theorem zeros (a b : W) (n : Nat) : Motion 0 (F a b) (F a (b ++ pow O n)) := by
  induction n generalizing b with
  | zero => intro i; exact ⟨i, by simp [Eight.run]⟩
  | succ n ih => simpa only [pow_succ, List.append_assoc] using (ih b).trans (pad _ _)

theorem pairs (a b : W) (m t : Nat) :
    Motion (((24+4*m)+22*m)*t)
      (F (a ++ pow U (2*t+1) ++ I ++ pow V m ++ K) (pow O 3 ++ b))
      (F (a ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (2*t) ++ b)) := by
  induction t generalizing a b with
  | zero => intro p; exact ⟨p, by simp [pow_zero, pow_succ, Eight.run]⟩
  | succ t ih =>
    let u := pow U (2*t+1)
    have split : pow U (2*(t+1)+1) = u ++ pow U 2 := pow_add U (2*t+1) 2
    have skip := fixedWindow (stepsSkip m) (a ++ u) b
    have shift := shiftTime (a ++ u ++ I) (pow O 3 ++ pow U 2 ++ b) m
    have rest := ih a (pow U 2 ++ b)
    simp only [List.append_assoc] at skip shift rest
    have h := (skip.trans shift).trans rest
    rw [split,Nat.mul_succ 2 t,pow_add U (2*t) 2,Nat.mul_succ]
    simpa only [u,List.append_assoc,Nat.add_comm] using h

def prepCost (t j : Nat) :=
  (24+6*(2*t+3)+6*j)+(21+6*(j+2))+22*(j+4)+((24+4*(j+4))+22*(j+4))*t

theorem prepPrint (p : W) (a t j : Nat) (ha : 1 ≤ a) :
    let d := 2*t+3
    let m := j+4
    Motion (prepCost t j)
      (F (p ++ pow U a ++ pow V d ++ K) (O ++ pow U j ++ O ++ O))
      (F (p ++ pow U (a-1) ++ V ++ U ++ I ++ pow V m ++ K) (pow O 3 ++ pow U (d-3))) := by
  dsimp only
  let d := 2*t+3
  let m := j+4
  let q := j+2
  let l := p ++ pow U (a-1) ++ V
  let u := pow U (2*t+1)
  have lastU : pow U a = pow U (a-1) ++ U := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have leftRun : pow U d = u ++ pow U 2 := pow_add U (2*t+1) 2
  have refl := fixedWindow (stepsReflect d j (by dsimp [d]; omega)) (p ++ pow U (a-1)) []
  have prior := refl.trans (zeros _ _ 5)
  have five : pow O 5 = O ++ O ++ pow O 3 := rfl
  have tr := fixedWindow (stepsTurn q) (l ++ u) (pow O 3)
  have sh := shiftTime (l ++ u ++ I) (pow O 3) m
  have rest := pairs l [] m t
  simp only [l,u,m,q, leftRun,five,List.append_assoc,List.append_nil] at prior tr sh rest
  have all := ((prior.trans tr).trans sh).trans rest
  simpa only [prepCost,lastU,l,u,m,d,Nat.add_sub_cancel,Nat.add_zero,List.append_assoc] using all

def tailCost (m : Nat) := (33+4*m)+(24+6*3+6*m)+(21+6*(m+2))+22*(m+4)

private theorem tailPrint (k m : Nat) (hk : 1 ≤ k) :
    Motion (tailCost m) (F (V ++ U ++ T ++ U ++ V ++ U ++ I ++ pow V m ++ K)
           (pow O 3 ++ pow U (2*k-2)))
        (F (pow V 2 ++ U ++ I ++ pow V (m+4) ++ K) (I ++ pow U (2*k-1))) := by
  have joinPairs : pow U 2 ++ pow U (2*k-2) = pow U (2*k) := by
    rw [← pow_add, show 2+(2*k-2) = 2*k by omega]
  have afterSpill := fixedWindow (stepsSpill m) (V ++ U ++ T) (pow U (2*k-2))
  have afterReflect := fixedWindow (stepsReflect 3 m (by decide)) V (O ++ pow U (2*k))
  have splitPair : pow U (2*k) = O ++ I ++ pow U (2*k-1) := by
    calc
      pow U (2*k) = pow U ((2*k-1)+1) := by congr 1; omega
      _ = _ := pow_front U _
  have afterTurn := fixedWindow (stepsTurn (m+2)) (pow V 2 ++ U) (I ++ pow U (2*k-1))
  have afterShifts := shiftTime (pow V 2 ++ U ++ I) (I ++ pow U (2*k-1)) (m+4)
  simp only [show pow O 3 = O ++ O ++ O by rfl, show pow V 2 = V ++ V by rfl,
    show pow V 3 = T ++ V by rfl, show pow U 3 = U ++ pow U 2 by rfl,
    show m+2+2=m+4 by omega,List.append_assoc,joinPairs,splitPair] at *
  exact ((afterSpill.trans afterReflect).trans afterTurn).trans afterShifts

/-- Exact number of printed moves from the canonical terminal input to the
    A1 configuration on its final tape. -/
theorem terminalPreExact (u x : Nat) (pos : Int) :
    let k := u+1
    ∃ p, Eight.run Record.standard (96*x^2+208*u*x+672*x+140*u+511)
      (Record.relabel (BB.encode (F (V++U++T++pow U 2++pow T k++pow D x++V++K) []) pos)) =
      Record.relabel (BB.encode (doneSite x k) p) := by
  dsimp only
  let p := V ++ U ++ T
  have vRun : pow V (2*u+3) = pow T (u+1) ++ V := by rw [pow_T_V,show 2*(u+1)+1 = 2*u+3 by omega]
  have pe := peelTime (p ++ pow U 2 ++ pow T (u+1)) (4*x)
  have pe' := (pe.trans (pad _ _)).trans (pad _ _)
  have pr := prepPrint p 2 u (8*x) (by decide)
  have ta := tailPrint (u+1) (8*x+4) (by omega)
  dsimp only at pr
  simp only [p,show pow U (2-1) = U by rfl,show 2*u+3-3=2*(u+1)-2 by omega,
    show 2*(4*x)=8*x by omega, vRun,List.append_assoc, Nat.add_zero] at pe' pr ta
  obtain ⟨i,h⟩ := ((pe'.trans pr).trans ta) pos
  refine ⟨i,?_⟩
  rw [Record.swap_run]
  apply congrArg Record.relabel
  simp only [pow_D,doneSite,List.append_assoc,show 8*x+4+4 = 8*x+8 by omega] at h ⊢
  have duration : 6*(4*x*(4*x))+24*(4*x)+prepCost u (8*x)+tailCost (8*x+4) =
    96*x^2+208*u*x+672*x+140*u+511 := by unfold prepCost tailCost; grind
  simpa only [duration] using h

#print axioms terminalPreExact
end BB.PrintedClock
