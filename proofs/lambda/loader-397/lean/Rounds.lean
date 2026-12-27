-- maxilism | CC BY 4.0 for original contributions
import Bridge
import Goal

/- Conditional endgame. Adapted from Goal. The measure bound
   and existence of restricted derivations are deliberately explicit. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes Loader
open BBZ.Free (threshold)

def RestrictedBd : Prop := ∀ {k : Nat} {r : Tm}, Bd k r →
  ∃ K P d, threshold K P d ≤ fgh 101 k ∧ RTree K P d [(bound (Rr r)).neg]
end BBZ.DOne
