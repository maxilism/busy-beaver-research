-- maxilism | CC BY 4.0 for original contributions
import EPick

/- Deterministic priority on a finite list of actions. Although later
   clauses are guarded by failure of earlier ones, idleness of the full
   list entails idleness of each action separately. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g : Ctx} {t : Lev} {A D : Act t} {L : List (Act t)} {S : View t g}
variable {K M P d W : Nat} {Γ : Hyps g}

private def silent (t : Lev) : Act t where
  run _ _ := .ar fun _ => False
  ren _ _ _ := rfl
  size := typeSlot t+2
  bound _ _ := Nat.zero_le _

def fold {t : Lev} : List (Act t) → Act t
  | [] => silent t
  | A::L => pick A (fold L)

theorem foldSize (b : typeSlot t+2 ≤ W) (h : ∀ A ∈ L, A.size ≤ W) :
    (fold L).size ≤ W+6*L.length := by
  induction L with
  | nil => simpa only [fold,silent,List.length_nil,Nat.mul_zero,Nat.add_zero] using b
  | cons A L ih =>
    have a := h A (.head _)
    have l := ih (fun D m => h D (.tail _ m))
    simp only [fold,pick,List.length_cons]; omega

private theorem silentLocal : Local (silent t) K M P (d+500) := by
  constructor
  · intro g Γ S x y _ p _
    exact .arithF fun _ e => e _ p
  · intro g Γ S T x _ _ _
    exact .iffI (.hyp (.head _)) (.hyp (.head _))
  · intro g Γ S x _ p
    exact .arithF fun _ e => e _ p
  · intro g Γ B i u v x y z _ _ p _ _
    rw [Act.priorAt] at p
    exact .arithF fun _ e => e _ p

private theorem taller {e : Nat} (p : Local A K M P d) (l : d ≤ e) : Local A K M P e := by
  constructor
  · intro g Γ S x y a i j; exact (p.unique a i j).mono l
  · intro g Γ S T x a b f; exact (p.stable x a b f).mono l
  · intro g Γ S x a i; exact (p.new a i).mono l
  · intro g Γ B i u v x y z b a m q h; exact (p.safe u v b a m q h).mono l

private theorem idleHead (u : (fires (pick A D) S).neg ∈ Γ) : RPrv M P 5 Γ (fires A S).neg := by
  refine RPrv.negI (RPrv.negE (.tail _ u) (RPrv.exE (.head _) (RPrv.exHere ?_)))
  exact .orL (.hyp (.head _))

private theorem idleTail (u : (fires (pick A D) S).neg ∈ Γ) : RPrv M P 11 Γ (fires D S).neg := by
  refine RPrv.negI (RPrv.negE (.tail _ u) (RPrv.exE (.head _) (RPrv.exHere ?_)))
  have v := more_mem (cell t) u
  simp only [Form.up,Form.ren,firesRen] at v
  exact .orR (.andI (idleHead (.tail _ (.tail _ v))) (.hyp (.head _)))

theorem foldIdle (w : (fold L).size+500 ≤ M) (u : (fires (fold L) S).neg ∈ Γ) (m : A ∈ L) :
    RPrv M P (50*(L.length+1)) Γ (fires A S).neg := by
  induction L generalizing Γ with
  | nil => cases m
  | cons D L ih =>
    rw [fold] at u w
    rcases List.mem_cons.mp m with rfl | m
    · exact (idleHead u).mono (by omega)
    · have l : (fold L).size+500 ≤ M := by simp only [pick] at w; omega
      have b : sz (fires (fold L) S).neg ≤ M := by
        have := firesSize (fold L) S
        simp only [pick] at w
        rw [sz]; omega
      refine RPrv.mono (d:=50*(L.length+1)+1) ?_ (by rw [List.length_cons]; omega)
      exact .have' _ b ((idleTail u).mono (by omega)) (ih l (.head _) m)

theorem foldLocal (p : ∀ A ∈ L, Local A K M P d) (w : (fold L).size+500 ≤ M) :
    Local (fold L) K M P (d+500*(L.length+1)) := by
  induction L with
  | nil => exact silentLocal
  | cons A L ih =>
    rw [fold] at w ⊢
    have l : (fold L).size+500 ≤ M := by simp only [pick] at w; omega
    have q := ih (fun D m => p D (.tail _ m)) l
    have a := taller (p A (.head _)) (Nat.le_add_right d (500*(L.length+1)))
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    exact pickLocal a q w

#print axioms foldSize
#print axioms foldIdle
#print axioms foldLocal
end FiniteTypes.Birth
