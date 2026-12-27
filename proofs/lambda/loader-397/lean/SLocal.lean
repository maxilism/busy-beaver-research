-- maxilism | CC BY 4.0 for original contributions
import SLoop
import SStable
import SUnique

/- Each bound argument preserves soundness. The soundness step costs
   at most 500*W+10000 for the same budget W at every iteration. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g : Ctx} {i t : Lev} {K M P d W : Nat}

private theorem bindSound {F : Prog t (i::g)} (p : Sound F K M P d)
    (b : amount F ≤ W) (w : W+1000 ≤ M) : Sound (bind F) K M P (d+(500*W+10000)) where
  unique := by
    intro h Γ S ρ x y l a c
    exact (bindUnique p (by omega) l a c).mono (by omega)
  stable := by
    intro h Γ S T ρ z l r e
    exact (bindStable p (by omega) ρ z l r e).mono (by omega)
  new := by
    intro h Γ S ρ z l a
    have l' := more_mem i l
    rw [Form.up,linRen] at l'
    refine RPrv.mono (d:=d+3) ?_ (by omega)
    refine RPrv.exE a (RPrv.andE (.head _) (RPrv.andE (.tail _ (.head _)) ?_))
    rw [Form.up,Form.ren,View.hasRen]
    exact p.new (S:=S.ren (wk i)) (ρ:=put (thenR ρ (wk i)) .z) (by inn) (.head _)
  safe := by
    intro h Γ B j u v ρ x y z big l a c m
    have l' := more_mem i l; have c' := more_mem i c; have m' := more_mem i m
    rw [Form.up,linRen] at l'
    rw [Form.up,tagRen] at c'
    rw [Form.up,Form.ren] at m'
    refine RPrv.mono (d:=d+3) ?_ (by omega)
    refine RPrv.exE a (RPrv.andE (.head _) (RPrv.andE (.tail _ (.head _)) ?_))
    rw [Form.up,earlierRen]
    exact p.safe u v (ρ:=put (thenR ρ (wk i)) .z) (x:=.s x) big (by inn) (.head _) (by inn) (by inn)

private theorem closeLocal {F : Prog t []} (p : Sound F K M P d) : Local (close F) K M P d where
  unique := by
    intro h Γ S x y l a b
    exact p.unique (S:=S) (ρ:=High.nilR) l a b
  stable := by
    intro h Γ S T z l r e
    exact p.stable High.nilR z l r e
  new := by
    intro h Γ S z l a
    exact p.new (S:=S) (ρ:=High.nilR) l a
  safe := by
    intro h Γ B i u v x y z big l a b m
    rw [Act.priorAt] at a
    exact p.safe u v (ρ:=High.nilR) big l a b m

private theorem loopBound (F : Prog t g) (p : Sound F K M P d) (b : budget F ≤ W) (w : W+1000 ≤ M) :
    Local (close (loop F)) K M P (d+g.length*(500*W+10000)) := by
  induction g generalizing d with
  | nil =>
    rw [loop,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact closeLocal p
  | cons i g ih =>
    have q := bindSound p (Nat.le_trans (amountBound F) b) w
    have r := ih (bind F) q (Nat.le_trans (bindBudget F) b)
    rw [loop,List.length_cons,Nat.succ_mul,Nat.add_comm (g.length*_),← Nat.add_assoc]
    exact r

/-- Eliminating the entire parameter list produces a local action. -/
theorem loopLocal (F : Prog t g) (p : Sound F K M P d) (w : budget F+1000 ≤ M) :
    Local (close (loop F)) K M P (d+g.length*(500*budget F+10000)) :=
  loopBound F p (Nat.le_refl _) w

#print axioms loopLocal
end FiniteTypes.Birth
