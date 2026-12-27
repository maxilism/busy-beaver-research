-- maxilism | CC BY 4.0 for original contributions
import HighSlice

set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]} {p q : V g (word t)} {m : VN g}

theorem pointSize (S : Form [t]) (T : Form [t,t]) (m : VN g) (p q : V g (word t)) :
    sz (point S T m p q) ≤ scale S T + 39 := by
  unfold point
  rw [sz_ren]
  exact compareSize _ _ _ _

theorem OrderedOn.lexUnique (o : OrderedOn Γ S T) (m : VN g) (w : scale S T+100 ≤ M) :
    RPrv M P (100*typeSlot t+2*limit S+343) Γ (anti (compareWords S T m m)) := by
  have a := wordsSize S T m
  have b := indexSize S T m
  have c := slotBound S T
  refine (lexPair (words S m) (index S T m) m ?_ (o.separate m (by omega))).mono (by omega)
  simp only [cell,typeSlot]; omega

theorem OrderedOn.pointAnti (o : OrderedOn Γ S T) (w : scale S T+100 ≤ M)
    (a : point S T m p q ∈ Γ) (b : point S T m q p ∈ Γ) :
    RPrv M P (100*typeSlot t+2*limit S+380) Γ (same q p) := by
  let L := compareWords S T m m
  have h := compareSize S T m m
  have r := slotBound S T
  have u : sz (anti L) ≤ M := by
    refine Nat.le_trans (antiSize L) ?_
    unfold L; simp only [typeSlot]; omega
  refine RPrv.have' _ u ((o.lexUnique m w).mono (by omega)) ?_
  refine antiAt L idR p q ?_ (.hyp (.tail _ a)) (.hyp (.tail _ b))
  rw [renId]; exact .head _

#print axioms OrderedOn.pointAnti
end FiniteTypes.Ordered.High
