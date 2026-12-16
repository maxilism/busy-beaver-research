import EnginePhysical
import EngineWindows
import Raise
import FinishPrep
import Interpret
import Prepare

namespace ClockRaise
open BB Eight BB.Engine

/-- A duration counted by the physical M3 transition table, at any head coordinate. -/
def Motion (n : Nat) (s t : Site) : Prop :=
  ∀ p : Int, ∃ p', Eight.run m3 n (BB.encode s p) = BB.encode t p'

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
    Motion (6*(n*n)+20*n) (F (a ++ pow U n ++ V ++ K) [])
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
    have e : 6*((n+1)*(n+1))+20*(n+1) =
      6*(n*n)+20*n+0+0+(20+6*1+6*(2*n)) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    rw [e,pow_front U n,show 2*(n+1) = 2*n+2 by omega]
    simpa only [show pow U 1 ++ I = K by rfl,List.append_assoc,show U ++ I = K by rfl] using g

theorem shiftTime (a b : W) (n : Nat) :
    Motion (18*n) (F (a ++ K) (pow U n ++ b)) (F (a ++ pow V n ++ K) b) := by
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

#print axioms peelTime
end ClockRaise

namespace BB.ClockPhysical
open Eight BB.Engine ClockRaise

/-- A rank-one evaluator rewrite runs on the physical M3 tape and expends
    at least the quadratic cost of its initial peel. -/
theorem rankOne (p : W) (x : Nat) (pos : Int) :
    ∃ n pos', 96*x^2 ≤ n ∧
      Eight.run m3 n (BB.encode (F (p ++ D ++ pow T 1 ++ pow D x ++ V ++ K) []) pos) =
        BB.encode (F (p ++ T ++ pow D (2*x+2) ++ V ++ K) []) pos' := by
  have hp := peelTime (p ++ D ++ T) (4*x)
  have hpp := (hp.trans (pad _ _)).trans (pad _ _)
  have front : pow T 1 = T := rfl
  have leftPow : pow V 3 = T ++ V := rfl
  have rPow : 2*(4*x) = 8*x := by omega
  have h : Motion (6*((4*x)*(4*x))+20*(4*x)+0+0)
      (F (p ++ D ++ pow T 1 ++ pow D x ++ V ++ K) [])
      (F (p ++ D ++ pow V 3 ++ K) (O ++ pow U (8*x) ++ O ++ O)) := by
    simpa only [front,leftPow,BB.pow_D,rPow,List.append_assoc] using hpp
  have prep := preparation proveReflect proveTurn proveShift proveSkip 4 0 (8*x) 0 (by decide)
  have finish := finishPrep proveSpill proveReflect proveClose proveShift 4 3 (8*x+4)
    (by decide) (by decide)
  have ru : pow U (8*x+4+4) = pow D (2*x+2) := by rw [BB.pow_D]; congr 1; omega
  have src : Tail
      (F (D ++ pow V 3 ++ K) (O ++ pow U (8*x) ++ O ++ O))
      (F (T ++ pow D (2*x+2) ++ V ++ K) []) := by
    dsimp only at prep
    simp only [Nat.add_zero,pow_zero,List.append_nil] at prep
    simpa only [D,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,pow_zero,List.nil_append,
      List.append_nil,ru,show pow V 1 = V by rfl,List.append_assoc] using prep.trans finish
  obtain ⟨pos₁,h₁⟩ := h pos
  obtain ⟨m,pos₂,h₂⟩ := realize (tailWhole (frameL p src)) pos₁
  refine ⟨6*((4*x)*(4*x))+20*(4*x)+0+0+m,pos₂,?_,?_⟩
  · show 96*x^2 ≤ 6*((4*x)*(4*x))+20*(4*x)+0+0+m
    have eqn : 6*((4*x)*(4*x)) = 96*x^2 := by
      rw [Nat.pow_two,show 96=6*(4*4) by decide]
      ac_rfl
    rw [eqn]; omega
  · rw [Eight.run_add,h₁]
    simpa only [pre,F,List.append_assoc] using h₂

#print axioms rankOne
end BB.ClockPhysical
