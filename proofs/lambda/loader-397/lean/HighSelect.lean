-- maxilism | CC BY 4.0 for original contributions
import HighParameters

/- Bind a single ordered argument in the definition of the first failure.
   Renaming the remaining parameters commutes with this construction. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {i k : Lev} {Γ : Hyps h} {P M d : Nat}

def removeArg (S : Form [pwr i]) (T : Form [pwr i,pwr i]) (a : Form (k::pwr i::g)) :=
  cutAt (first (bad (allowed S .z) a) (order T)) a

theorem removeSize (S : Form [pwr i]) (T : Form [pwr i,pwr i]) (a : Form (k::pwr i::g)) :
    sz (removeArg S T a) ≤ max (scale S T) (max (typeSlot k) (sz a)) + 18 := by
  let A := allowed S (.z : V (pwr i::g) (pwr i))
  let L := order (g:=g) T
  have e : sz A = sz S := sz_ren _ _
  have l : sz L = sz T := sz_ren _ _
  have f := (minCost A a L).1
  have c := (Ordered.cost A (first (bad A a) L) a).2.2.1
  unfold size at f
  unfold scale limit
  simp only [typeSlot]
  change sz (cutAt (first (bad A a) L) a) ≤ _
  omega

theorem cutLift (f : Form (pwr i::g)) (a : Form (k::pwr i::g)) (ρ : Ren g h) :
    (cutAt f a).ren (lift k ρ) = cutAt (f.ren (lift (pwr i) ρ)) (binary a ρ) := by
  unfold cutAt line binary
  simp only [Form.ren,ren_ren]
  congr 2
  · exact ren_ext _ _ _ (by intro j v; cases v <;> rfl)
  · apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl

theorem removeRen (S : Form [pwr i]) (T : Form [pwr i,pwr i]) (a : Form (k::pwr i::g))
    (ρ : Ren g h) :
    (removeArg S T a).ren (lift k ρ) = removeArg S T (binary a ρ) := by
  have q : (order T).ren (lift (pwr i) (lift (pwr i) ρ)) = order T := orderRen T ρ
  simp only [removeArg,cutLift,firstRen,bad,Form.ren,allowedRen,hasSetRen,q]
  rfl

theorem useTotal (S : Form [pwr i]) (a : Form (k::pwr i::g)) (ρ : Ren g h) (x : V h (pwr i))
    (b : allowed S x ∈ Γ) (e : total (allowed S .z) (binary a ρ) ∈ Γ) :
    RPrv M P 5 Γ (hasSet (a.ren (lift k (put ρ x)))) := by
  have v : (binary a ρ).ren (lift k (plug x)) = a.ren (lift k (put ρ x)) := by
    unfold binary
    rw [ren_ren]
    apply ren_ext
    intro j y
    cases y with
    | z => rfl
    | s y => cases y <;> rfl
  refine RPrv.allE (a:=(allowed S .z).imp (hasSet (binary a ρ))) e x ?_
  unfold Form.atV
  rw [impRen,allowedRen,hasSetRen,v]
  exact RPrv.mp (.head _) (.hyp (.tail _ b))

end FiniteTypes.Ordered.High
