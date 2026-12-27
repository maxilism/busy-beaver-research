-- maxilism | CC BY 4.0 for original contributions
import SingleCost
import EList

/- No well-order construction, comparison of stages, or simultaneous
   scheduling over a finite signature remains in the hypothesis. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes FiniteTypes.Guard FiniteTypes.Birth BBZ.Free

/-- One action for one arbitrary formula with its actual free parameters.
    Its size and local proofs do not depend on the other actions. -/
def SingleTemplate : Prop := ∀ K H : Nat, ∀ a : Template K H,
  ∃ A : Act (atLevel K), Handles A a (fgh 60 (K+H+1000))

theorem singleRules (p : SingleTemplate) : BirthRules := by
  intro K P d _ L l
  let W := fgh 60 (K+2*d+1000)
  obtain ⟨b,y,m⟩ := singleCost K P d
  have z : K ≤ typeSlot (atLevel K) := by rw [slotLevel]; omega
  rw [← slotLevel K] at b m
  have w : 5000*(W+(typeSlot (atLevel K)+L.length)+100)^2 ≤ birthBudget K P d := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left l _) _) _) 2)) m
  obtain ⟨R,N,g⟩ := fromSingle (P:=P) L z y b w (fun a _ => p K (2*d) a)
  exact ⟨_,R,N,_,_,Nat.le_refl _,Nat.le_refl _,g⟩

theorem singleBd (p : SingleTemplate) : RestrictedBd := birthBd (singleRules p)

#print axioms singleRules
#print axioms singleBd
end BBZ.DOne
