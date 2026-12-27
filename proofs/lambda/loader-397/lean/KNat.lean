-- maxilism | CC BY 4.0
import FNat

/-! Numerical depth for hzyhhzy’s calculus. -/
set_option autoImplicit false
namespace BBZ.Free
open FiniteTypes
variable {g : Ctx}

/-- Nesting depth of a numerical bound. `join` counts as the maximum. -/
def depth : Cap g → Nat
  | .zero | .var _ => 0
  | .more a | .exp a => depth a + 1
  | .join a b => max (depth a) (depth b)
end BBZ.Free
