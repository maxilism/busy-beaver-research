-- maxilism | CC BY 4.0
import Normal
import Chain

/-! The 519-bit term against Loader's number, with the arithmetic model of Loader's program in Loader.lean.
    The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Code
open BBZ.Head FiniteTypes
/-- Loader's program returns Loader.number. The 519-bit term has exactly one normal form P, P = λf.λx.f^d x with
    Loader.number < d, so Loader.number is also smaller than the size of P in bits, 5d+6. -/
theorem beats_loader : Beta.size program = 519 ∧ Loader.Returns Loader.number ∧
    ∃ P d, Beta.Reds program P ∧ Beta.Normal P ∧ (∀ Q, Beta.Reds program Q → Beta.Normal Q → Q = P) ∧
      P = Beta.church d ∧ Beta.size P = 5*d+6 ∧ Loader.number < d := by
  obtain ⟨x,h0,h1,_,h,_,_,P,red,nf,size,e,uniq⟩ := normal519
  have step := fun j => (h j).1
  obtain ⟨r,l⟩ := loader_lt h1 (chain_up h0 h1 step) step
  exact ⟨program_size,r,P,x 16,red,nf,uniq,e,size,l⟩
end BBZ.Code
#print axioms BBZ.Code.beats_loader
