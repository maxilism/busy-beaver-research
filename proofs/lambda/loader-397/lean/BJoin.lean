-- maxilism | CC BY 4.0 for original contributions
import BCompare
import BJoinBase

/- Specialize the chain-union argument to deterministic orders. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
variable {g : Ctx} {k : Lev} {R N : Rule k} {B U : V g (book k)}
variable {M P d : Nat} {Γ : Hyps g}

theorem joinLin (f : Laws R N M P d) (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ) :
    RPrv M P (d+40*cost R+6000) Γ (lin U) :=
  (joinLinOf (comparable f w) w j).mono (by omega)

theorem joinInit (f : Laws R N M P d) (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (a : valid R B ∈ Γ) : RPrv M P (d+40*cost R+6000) Γ (Birth.initial B U) :=
  (joinInitOf (comparable f w) w j a).mono (by omega)

#print axioms joinLin
#print axioms joinInit
end FiniteTypes.Birth
