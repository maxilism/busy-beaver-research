-- maxilism | CC BY 4.0 for original contributions
import HighGraph

/- Project an arbitrary class of words onto the fixed alphabet. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}

def coordAt (S : Form [t]) (m i : VN g) : Form (t::word t::g) :=
  fiber S .z (.s m) (.s i)

theorem imageAllowed (S : Form [t]) (m i : VN g) (F : Form (word t::g)) :
    RPrv M P 12 Γ (.all t ((cutAt F (coordAt S m i)).imp (allowed S .z))) := by
  apply RPrv.allI
  apply RPrv.impI
  unfold cutAt
  refine RPrv.exE (.head _) ?_
  unfold line coordAt fiber Form.up
  rw [readRen,allowedRen]
  unfold readAt
  refine RPrv.andE (.head _) ?_
  exact RPrv.andE (.tail _ (.head _)) (.hyp (.head _))

theorem imageBound (S : Form [t]) (m i : VN g) (F : Form (word t::g)) :
    sz (cutAt F (coordAt S m i)) ≤ max (sz F) (limit S) + 3 := by
  have a : sz (coordAt S m i) ≤ limit S + 1 := fiberSize _ _ _ _
  have b : 7*typeSlot t + 100 ≤ limit S := Nat.le_max_right _ _
  simp only [cutAt,line,sz,sz_ren,cell,typeSlot]
  omega

#print axioms imageAllowed
end FiniteTypes.Ordered.High
