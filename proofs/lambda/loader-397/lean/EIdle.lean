-- maxilism | CC BY 4.0 for original contributions
import EOne
import ELaws

/- If the union has no fresh next point then no action of the finite
   priority list can fire. This lemma covers its combined action. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g : Ctx} {t : Lev} {K M P d e : Nat} {Γ : Hyps g} {A : Act t}
variable {B : V g (book (cell t))}

theorem Local.idle (p : Local A K M P d) (w : weight A.prior A.next + 500 ≤ M)
    (v : valid A.prior B ∈ Γ) (h : (fresh A.next B).neg ∈ Γ) :
    RPrv M P (d+10) Γ (fires A (whole B)).neg := by
  have u : typeSlot (cell t) ≤ cost A.prior := Nat.le_max_left _ _
  unfold weight scale at w
  refine .negI (.negE (.tail _ h) ?_)
  refine RPrv.have' (lin B) (Nat.le_trans (linSize _) (by omega)) ((linOf (.tail _ v)).mono (by omega)) ?_
  exact (p.emit (.head _) (.tail _ (.head _))).mono (by omega)

theorem Local.inert (p : Local A K M P d) (w : weight A.prior A.next + 500 ≤ M)
    (v : valid A.prior B ∈ Γ) (c : closed A.next B ∈ Γ) :
    RPrv M P (d+12) Γ (fires A (whole B)).neg := by
  have u : typeSlot (cell t) ≤ cost A.prior := Nat.le_max_left _ _
  unfold weight scale at w
  refine .negI ?_
  refine RPrv.have' (lin B) (Nat.le_trans (linSize _) (by omega)) ((linOf (.tail _ v)).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (freshSize _ _) (by omega))
    ((p.emit (.head _) (.tail _ (.head _))).mono (by omega)) ?_
  exact (noMore (.tail _ (.tail _ (.tail _ c))) (.head _)).mono (by omega)

theorem Local.up (p : Local A K M P d) (l : d ≤ e) : Local A K M P e := by
  refine ⟨fun i a b => (p.unique i a b).mono l,fun x a b c => (p.stable x a b c).mono l,
    fun i a => (p.new i a).mono l,?_⟩
  intro g Δ B i u v x y z b a h j m
  exact (p.safe u v b a h j m).mono l

#print axioms Local.inert
end FiniteTypes.Birth
