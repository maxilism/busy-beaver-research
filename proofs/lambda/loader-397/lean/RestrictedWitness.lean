import LeafCost
import SComplete
/- Proof of the restricted numerical premise. Free Return, calculus and
   extraction by hzyhhzy. d1 by maxilism (CC BY 4.0). -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes
theorem templates : SingleTemplate := fun K H a => Birth.concrete a (leafCost K H)
theorem restricted : RestrictedBd := singleBd templates
#print axioms templates
#print axioms restricted
end BBZ.DOne
