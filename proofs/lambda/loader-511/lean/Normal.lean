-- maxilism | CC BY 4.0
import FAll
import NRun

/-! The normal form of the 511-bit term under ordinary beta reduction. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Code
open BBZ.Head FiniteTypes

/-- `size` is the length of the printed bit string. -/
theorem size_blc (t : E) : (blc t).length = Beta.size t := by
  induction t with
  | var j => simp only [blc,Beta.size,String.length_append,String.length_ofList,List.length_replicate]; rfl
  | ap p q ih jh => simp only [blc,Beta.size,String.length_append,ih,jh]; change 2+_+_ = _; omega
  | lam p ih => simp only [blc,Beta.size,String.length_append,ih]; change 2+_ = _; omega

theorem program_closed : Beta.Closed program := by unfold Beta.Closed; decide
theorem program_size : Beta.size program = 511 := by decide

/-- The 511-bit term reduces to λf.λx.f^d x, d = x 27, for the chain x of `term511`.
    That is its only normal form, and it has 5d+6 bits. -/
theorem normal511 : ∃ x : Nat → Nat, x 0 = 3 ∧ 65536 ≤ x 1 ∧
    (∀ j, x j ≤ x (j+1) ∧ Free.B (x j) ≤ x (j+1) ∧ Free.pows (x j) 2 ≤ x (j+1)) ∧
    Runs (.close program []) [.mark,.mark] (x 27) ∧
    (∀ {R : Nat → Nat → Prop}, Derivable (bound R) →
      ∃ N, ∀ j, N ≤ x j → ∃ w, w ≤ x (j+1) ∧ R (x j) w) ∧
    ∃ P, Beta.Reds program P ∧ Beta.Normal P ∧ Beta.size P = 5 * x 27 + 6 ∧
      P = Beta.church (x 27) ∧ ∀ Q, Beta.Reds program Q → Beta.Normal Q → Q = P := by
  obtain ⟨x,a,b,d,r,w⟩ := term511
  have e : iter Free.D 3 27 = x 27 := Beta.runs_unique program_runs r
  have h := program_ok
  have two : 2 ≤ iter Free.D 3 27 := (Free.iter3 27).1
  rw [e] at h two
  obtain ⟨red,nf,size,uniq⟩ := Beta.exact_of_num h two
  exact ⟨x,a,b,d,r,w,_,red,nf,size,rfl,uniq⟩
end BBZ.Code
#print axioms BBZ.Code.normal511
#print axioms BBZ.Code.program_closed
#print axioms BBZ.Code.program_size
