-- maxilism | CC BY 4.0
import SimB
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CSource
open Loader
variable {o : Bool}

theorem gS {f v y t n k : Nat} {c : Int} (h : subst f v y c t = some n) (hc : c ≤ 6) (l : f+1 ≤ k) : Gives o k .S [(v:Int),(y:Int),c,(t:Int)] n := (cSA f).1 h hc l
theorem gA {f y x n k : Nat} (h : apply f y x = some n) (l : f+1 ≤ k) : Gives o k .A [(y:Int),(x:Int)] n := (cSA f).2 h l

/-- Memory inside D: x c t u from the state of the model, f and d arbitrary. -/
def mem (g : Gl) (s : St) (f d : Option Int) : Mem := ⟨g,{x := some s.xx, c := some s.context, t := some s.term, u := some s.type, f := f, d := d}⟩

theorem bit (a x : Nat) : (band (a:Int) ((x%2 : Nat):Int) ≠ 0) ↔ (a%2 = 1 ∧ x%2 = 1) := by
  show ((a &&& (x%2) : Nat):Int) ≠ 0 ↔ _
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h]; simp
  · rw [h,Nat.and_one_is_mod]; omega
theorem notbit (u x : Nat) : (bor (band (uop .bnot (u:Int)) 2) ((x%2 : Nat):Int) ≠ 0) ↔ (u/2%2 = 0 ∨ x%2 = 1) := by
  have e : uop .bnot (u:Int) = Int.negSucc u := by simp only [uop]; omega
  have e2 : (2:Int) = Int.ofNat 2 := rfl
  have h : 2 &&& u = 2*(u/2%2) := by
    apply Nat.eq_of_testBit_eq; intro i
    rcases i with _|_|i
    · simp
    · have a1 : (2 &&& u)/2 = 1 &&& (u/2) := Nat.and_div_two
      have a2 : 1 &&& (u/2) = u/2%2 := Nat.one_and_eq_mod_two _
      simp only [Nat.testBit_succ,Nat.testBit_zero,a1,a2]
      congr 1; apply propext; omega
    · have : Nat.testBit 2 (i+1+1) = false := by simp [Nat.testBit_succ]
      rw [Nat.testBit_and,this,Bool.false_and]
      rcases Nat.mod_two_eq_zero_or_one (u/2) with h|h <;> rw [h] <;> simp [Nat.testBit_succ]
  rw [e,e2]
  show (((2 ^^^ (2 &&& u)) ||| (x%2) : Nat):Int) ≠ 0 ↔ _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rcases Nat.mod_two_eq_zero_or_one (u/2) with h'|h' <;> rw [h,h'] <;> decide
end CSource
