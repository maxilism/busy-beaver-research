-- maxilism | CC BY 4.0
import Normal
import Chain

/-! The 473-bit term against Loader's number, with the arithmetic model of Loader's program in Loader.lean.
    The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Code
open BBZ.Head FiniteTypes
/-- Loader's program returns Loader.number. The 473-bit term has exactly one normal form P, P = λf.λx.f^d x with
    Loader.number < d, so Loader.number is also smaller than the size of P in bits, 5d+6. -/
theorem beats_loader : Beta.size program = 473 ∧ Loader.Returns Loader.number ∧
    ∃ P d, Beta.Reds program P ∧ Beta.Normal P ∧ (∀ Q, Beta.Reds program Q → Beta.Normal Q → Q = P) ∧
      P = Beta.church d ∧ Beta.size P = 5*d+6 ∧ Loader.number < d := by
  obtain ⟨x,_,h1,_,h,_,_,P,red,nf,size,e,uniq⟩ := normal473
  have up : ∀ i n, x i ≤ x (i+n) := by
    intro i n; induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans ih (h (i+n)).1
  obtain ⟨r,l⟩ := loader_lt12 (by omega) (fun j => (h j).1) (fun j => (h j).2.1)
  exact ⟨program_size,r,P,x 16,red,nf,uniq,e,size,Nat.lt_of_lt_of_le l (up 12 4)⟩
end BBZ.Code
#print axioms BBZ.Code.beats_loader
