-- maxilism | CC BY 4.0
import FAll
import NRun

/-! The normal form of the 473-bit term under ordinary beta reduction. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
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
theorem program_size : Beta.size program = 473 := by decide

/-- The 473-bit term reduces to λf.λx.f^d x, d = x 16, for the chain x of `term473`.
    That is its only normal form, and it has 5d+6 bits. -/
theorem normal473 : ∃ x : Nat → Nat, x 0 = 2 ∧ x 1 = 256 ∧ Free.pows 256 256 ≤ x 2 ∧
    (∀ j, x j ≤ x (j+1) ∧ Free.B (x j) ≤ x (j+1) ∧ Free.pows (x j) 2 ≤ x (j+1)) ∧
    Runs (.close program []) [.mark,.mark] (x 16) ∧
    (∀ {R : Nat → Nat → Prop}, Derivable (bound R) →
      ∃ N, ∀ j, N ≤ x j → ∃ w, w ≤ x (j+1) ∧ R (x j) w) ∧
    ∃ P, Beta.Reds program P ∧ Beta.Normal P ∧ Beta.size P = 5 * x 16 + 6 ∧
      P = Beta.church (x 16) ∧ ∀ Q, Beta.Reds program Q → Beta.Normal Q → Q = P := by
  obtain ⟨x,a,b,c,d,r,w⟩ := term473
  have e : iter Free.DN 2 16 = x 16 := Beta.runs_unique program_runs r
  have h := program_ok
  have two : 2 ≤ iter Free.DN 2 16 := Free.iterN_two 16
  rw [e] at h two
  obtain ⟨red,nf,size,uniq⟩ := Beta.exact_of_num h two
  exact ⟨x,a,b,c,d,r,w,_,red,nf,size,rfl,uniq⟩
end BBZ.Code
#print axioms BBZ.Code.normal473
#print axioms BBZ.Code.program_closed
#print axioms BBZ.Code.program_size
