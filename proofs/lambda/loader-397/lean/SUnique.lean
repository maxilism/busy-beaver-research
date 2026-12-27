-- maxilism | CC BY 4.0 for original contributions
import SBind
import SAnti

/- The witnesses of two outputs are both eligible. Leastness makes
   them equal. One structural substitution then gives two outputs at
   the same environment. No minimum-existence assumption is needed. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {i t : Lev} {g h : Ctx} {Γ : Hyps h} {M P K d : Nat} {S : View t h}
variable {F : Prog t (i::g)} {ρ : Ren g h} {x y : V h i} {z z' : V h (cell t)}

private theorem chosenCmp (a : chosen F S ρ x z ∈ Γ) (b : chosen F S ρ y z' ∈ Γ) :
    RPrv M P 10 Γ (S.cmp x y) := by
  refine RPrv.andE a (RPrv.andE (.tail _ (.head _)) (RPrv.allE (.tail _ (.head _)) y ?_))
  simp only [Form.atV,impRen,eligibleRen,View.cmpRen,View.renRen]
  rw [S.renId (thenR (wk i) (plug y)) (fun _ => rfl)]
  refine RPrv.mp (.head _) ?_
  refine RPrv.andE (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b))))) ?_
  refine RPrv.andI (.hyp (.head _)) (RPrv.andE (.tail _ (.head _)) (RPrv.exI z' ?_))
  rw [readyAt]
  exact .hyp (.head _)

private theorem runMove (w : amount F+1000 ≤ M) (e : Eqv x y ∈ Γ)
    (a : F.run S (put ρ x) z ∈ Γ) : RPrv M P (2*amount F+10) Γ (F.run S (put ρ y) z) := by
  let A := F.run (S.ren (wk i)) (put (thenR ρ (wk i)) .z) (.s z)
  have r (v : V h i) : A.atV v = F.run S (put ρ v) z := by
    unfold A
    rw [Form.atV,F.ren,afterPut,View.renRen,S.renId (thenR (wk i) (plug v)) (fun _ => rfl)]
    rfl
  have l : dep A ≤ amount F := Nat.le_trans (dep_sz A)
    (Nat.le_trans (F.bound _ _ _) (Nat.le_max_right _ _))
  rw [← r x] at a
  rw [← r y]
  exact (High.eqMove A (by unfold amount at w; omega) e a).mono (by omega)

private theorem chosenUnique (p : Sound F K M P d) (w : amount F+1000 ≤ M)
    (l : lin S.base ∈ Γ) (a : chosen F S ρ x z ∈ Γ) (b : chosen F S ρ y z' ∈ Γ) :
    RPrv M P (d+500*amount F+9998) Γ (Eqv z z') := by
  have t' : 7*typeSlot t+typeSlot i+200 ≤ amount F := Nat.le_max_left _ _
  have f : F.size ≤ amount F := Nat.le_max_right _ _
  refine RPrv.have' (S.cmp x y) (Nat.le_trans (S.cmpSize _ _) (by omega))
    ((chosenCmp a b).mono (by omega)) ?_
  refine RPrv.have' (S.cmp y x) (Nat.le_trans (S.cmpSize _ _) (by omega))
    ((chosenCmp (.tail _ b) (.tail _ a)).mono (by omega)) ?_
  refine RPrv.have' (Eqv x y) (Nat.le_trans (sz_Eqv _ _) (by omega))
    ((cmpAnti (S:=S) (by omega) (.tail _ (.tail _ l)) (.tail _ (.head _)) (.head _)).mono (by omega)) ?_
  refine RPrv.have' (F.run S (put ρ y) z) (Nat.le_trans (F.bound _ _ _) (by omega)) ?_ ?_
  · refine RPrv.andE (.tail _ (.tail _ (.tail _ a))) (RPrv.andE (.tail _ (.head _)) ?_)
    exact (runMove w (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)).mono (by omega)
  · refine RPrv.andE (.tail _ (.tail _ (.tail _ (.tail _ b)))) (RPrv.andE (.tail _ (.head _)) ?_)
    exact (p.unique (S:=S) (ρ:=put ρ y) (by inn) (by inn) (.head _)).mono (by omega)

theorem bindUnique (p : Sound F K M P d) (w : amount F+1000 ≤ M)
    (l : lin S.base ∈ Γ) (a : (bind F).run S ρ z ∈ Γ) (b : (bind F).run S ρ z' ∈ Γ) :
    RPrv M P (d+500*amount F+10000) Γ (Eqv z z') := by
  have b' := more_mem i b
  rw [Form.up,(bind F).ren] at b'
  have l' := more_mem i (more_mem i l)
  simp only [Form.up,linRen] at l'
  refine RPrv.exE a (RPrv.exE (.tail _ b') ?_)
  rw [Eqv_up,Eqv_up]
  refine chosenUnique (x:=.s .z) (y:=.z) (S:=(S.ren (wk i)).ren (wk i))
    (ρ:=thenR (thenR ρ (wk i)) (wk i)) p w (.tail _ (.tail _ l')) ?_ (.head _)
  simp only [more,List.map_cons,Form.up,chosenRen]
  exact .tail _ (.head _)

#print axioms bindUnique
end FiniteTypes.Birth
