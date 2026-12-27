-- maxilism | CC BY 4.0 for original contributions
import BPull

/- Pulling the order laws back to tagged values. To compose two comparisons
   first align their middle tags by functionality. For antisymmetry the two
   outside tags are then also aligned, and injectivity recovers the values. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
open Ordered.High (order orderRen anti antiRen antiAt eqMove)
variable {g h : Ctx} {j t : Lev} {R : Rule (cell t)} {u : Le j t}
variable {x y z : V g j} {p q r s : V g (cell t)} {M P d : Nat} {Γ : Hyps g}

private theorem trClosed (R : Rule (cell t)) (ρ : Ren g h) :
    (transitive (order (ordering R))).ren ρ = transitive (order (ordering R)) := by
  rw [transRen]
  exact congrArg transitive (orderRen _ _)

private theorem antiClosed (R : Rule (cell t)) (ρ : Ren g h) :
    (anti (order (ordering R))).ren ρ = anti (order (ordering R)) := by
  rw [antiRen]
  exact congrArg anti (orderRen _ _)

private theorem giveCmp (a : tag u p x ∈ Γ) (b : tag u q y ∈ Γ)
    (e : RPrv M P d Γ (labelLe R p q)) : RPrv M P (d+4) Γ (precedes R u x y) := by
  refine RPrv.exI p ?_
  simp only [Form.atV,Form.ren,tagRen,labelLeRen]
  refine RPrv.exI q ?_
  simp only [Form.atV,Form.ren,tagRen,labelLeRen]
  exact RPrv.andI (.hyp a) (RPrv.andI (.hyp b) e)

private theorem openCmp {C : Form g} (e : precedes R u x y ∈ Γ)
    (k : ∀ {h : Ctx} {Δ : Hyps h} (ρ : Ren g h) {p q : V h (cell t)},
      (∀ {A : Form g}, A ∈ Γ → A.ren ρ ∈ Δ) → tag u p (ρ x) ∈ Δ → tag u q (ρ y) ∈ Δ →
      labelLe R p q ∈ Δ → RPrv M P d Δ (C.ren ρ)) : RPrv M P (d+4) Γ C := by
  unfold precedes at e
  refine RPrv.exE e (RPrv.exE (.head _) (RPrv.andE (.head _) (RPrv.andE (.tail _ (.head _)) ?_)))
  simp only [Form.up,ren_ren]
  refine k _ ?_ (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.head _))
  intro A i
  rw [← ren_ren]
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (more_mem _ (.tail _ (more_mem _ i)))))))

private theorem align (w : scale R+500 ≤ M) (a : tag u r y ∈ Γ) (b : tag u q y ∈ Γ)
    (e : labelLe R r s ∈ Γ) : RPrv M P (100*scale R+501) Γ (labelLe R q s) := by
  have l : typeSlot (cell t)+6 ≤ M := by simp only [scale,cell,typeSlot] at w ⊢; omega
  refine RPrv.have' _ (Nat.le_trans (sz_Eqv r q) l) ?_ ?_
  · exact (tagUnique u (by unfold scale at w; omega) a b).mono (by unfold scale; omega)
  let A := labelLe R (.z : V (cell t::g) (cell t)) (.s s)
  have v (x : V g (cell t)) : A.atV x = labelLe R x s := labelLeRen _ _ _ _
  have h : dep A ≤ cost R + 160 := Nat.le_trans (dep_sz _) (labelLeSize _ _ _)
  rw [← v q]
  refine (eqMove A (x:=r) l (.head _) ?_).mono (by unfold scale; omega)
  rw [v]; exact .tail _ e

private theorem through {C : Form g} (w : scale R+500 ≤ M)
    (e : precedes R u x y ∈ Γ) (f : precedes R u y z ∈ Γ)
    (k : ∀ {h : Ctx} {Δ : Hyps h} (ρ : Ren g h) {p q s : V h (cell t)},
      (∀ {A : Form g}, A ∈ Γ → A.ren ρ ∈ Δ) → tag u p (ρ x) ∈ Δ → tag u q (ρ y) ∈ Δ →
      tag u s (ρ z) ∈ Δ → labelLe R p q ∈ Δ → labelLe R q s ∈ Δ →
      RPrv M P (100*scale R+510) Δ (C.ren ρ)) : RPrv M P (100*scale R+519) Γ C := by
  refine openCmp e ?_
  intro _ _ ρ p q up a b i
  have f' := up f
  rw [precedesRen] at f'
  refine openCmp f' ?_
  intro _ _ σ r s lift c l v
  have a' := lift a; have b' := lift b; have i' := lift i
  rw [tagRen] at a' b'
  rw [labelLeRen] at i'
  refine RPrv.have' _ (Nat.le_trans (labelLeSize R (σ q) s) (by unfold scale at w; omega))
    ((align w c b' v).mono (by omega)) ?_
  rw [ren_ren]
  refine k _ ?_ (.tail _ a') (.tail _ b') (.tail _ l) (.tail _ i') (.head _)
  intro A h
  rw [← ren_ren]
  exact .tail _ (lift (up h))

private theorem step (w : scale R+500 ≤ M) (tr : transitive (order (ordering R)) ∈ Γ)
    (e : precedes R u x y ∈ Γ) (f : precedes R u y z ∈ Γ) :
    RPrv M P (100*scale R+519) Γ (precedes R u x z) := by
  refine through w e f ?_
  intro _ _ ρ p q s up a _ b i l
  rw [precedesRen]
  refine giveCmp a b ?_
  rw [← orderingAt R ρ p s]
  refine Ordered.chain _ ρ p q s (up tr) ?_ ?_
  · rw [orderingAt]; exact i
  · rw [orderingAt]; exact RPrv.hyp l

private theorem tie (w : scale R+500 ≤ M) (an : anti (order (ordering R)) ∈ Γ)
    (e : precedes R u x y ∈ Γ) (f : precedes R u y x ∈ Γ) :
    RPrv M P (100*scale R+519) Γ (Eqv y x) := by
  refine through w e f ?_
  intro h Δ ρ p q s up a b c i l
  have v : 7*typeSlot t+100 ≤ M := by unfold scale at w; omega
  have m : typeSlot (cell t)+6 ≤ M := by simp only [typeSlot]; omega
  rw [Eqv_ren]
  refine RPrv.have' _ (Nat.le_trans (sz_Eqv s p) m)
    ((tagUnique u v c a).mono (by unfold scale; omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (sz_Eqv q p) m) ?_ ?_
  · refine antiAt _ ρ p q (.tail _ (up an)) ?_ ?_
    · rw [orderingAt]; exact RPrv.hyp (.tail _ i)
    rw [orderingAt]
    let A := labelLe R (.s q) (.z : V (cell t::h) (cell t))
    have d : dep A ≤ cost R + 160 := Nat.le_trans (dep_sz _) (labelLeSize _ _ _)
    have eq (r : V h (cell t)) : A.atV r = labelLe R q r := labelLeRen _ _ _ _
    rw [← eq p]
    refine (eqMove A (x:=s) m (.head _) ?_).mono (by unfold scale; omega)
    rw [eq]; exact .tail _ l
  exact (tagInjEq u v (.tail _ (.tail _ b)) (.tail _ (.tail _ a)) (.head _)).mono (by unfold scale; omega)

/-- Transitivity and antisymmetry along tags require neither inhabitation
    nor a well-order hypothesis, nor even that the values are in the field. -/
theorem pullLine (u : Le j t) (w : scale R+500 ≤ M)
    (tr : transitive (order (ordering R)) ∈ Γ) (an : anti (order (ordering R)) ∈ Γ) :
    RPrv M P (100*scale R+6000) Γ ((transitive (order (compareOn R u))).conj
      (anti (order (compareOn R u)))) := by
  refine RPrv.andI (RPrv.allI (RPrv.allI (RPrv.allI ?_))) (RPrv.allI (RPrv.allI ?_))
  · rw [acrossEq]
    simp only [compareHere,precedesRen]
    have a := more_mem j (more_mem j (more_mem j tr))
    simp only [Form.up,trClosed] at a
    refine RPrv.impI (RPrv.impI ?_)
    exact (step w (.tail _ (.tail _ a)) (.tail _ (.head _)) (.head _)).mono (by omega)
  · rw [compareHere,precedesRen]
    have a := more_mem j (more_mem j an)
    simp only [Form.up,antiClosed] at a
    refine RPrv.impI (RPrv.andE (.head _) ?_)
    exact (tie w (.tail _ (.tail _ (.tail _ a))) (.head _) (.tail _ (.head _))).mono (by omega)

#print axioms pullLine
end FiniteTypes.Birth
