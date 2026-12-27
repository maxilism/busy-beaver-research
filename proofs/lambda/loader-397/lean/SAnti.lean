-- maxilism | CC BY 4.0 for original contributions
import SData

/- Pull back antisymmetry from the local book, before any choice of
   parameters. The two comparisons may use different tag witnesses.
   Functionality aligns the witnesses and injectivity recovers the values. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
open Ordered.High (eqMove eqRefl eqSymm)
variable {i t : Lev} {h : Ctx} {Γ : Hyps h} {M P d : Nat} {S : View t h}
variable {x y : V h i} {p q r s : V h (cell t)}

private theorem lexAnti (w : 7*typeSlot t+1000 ≤ M) (l : lin S.base ∈ Γ)
    (a : S.lex p q ∈ Γ) (b : S.lex q p ∈ Γ) : RPrv M P 30 Γ (Eqv p q) := by
  refine RPrv.andE a (.andE (.tail _ (.tail _ b)) ?_)
  refine RPrv.orE (.tail _ (.tail _ (.tail _ (.head _))))
    (.orE (.tail _ (.tail _ (.head _))) ?_ ?_) (.hyp (.head _))
  · have m : typeSlot (cell t)+150 ≤ M := by simp only [typeSlot]; omega
    refine RPrv.have' _ (Nat.le_trans (ltSize S.base p p) m)
      ((chainOf (by inn) (.tail _ (.head _)) (.head _)).mono (by decide)) ?_
    exact RPrv.andE (.head _) (.negE (.tail _ (.head _)) ((eqRefl p).mono (by decide)))
  · exact (eqSymm (.head _)).mono (by decide)

private theorem alignLex (u : Le i t) (w : 7*typeSlot t+1000 ≤ M)
    (a : tag u p x ∈ Γ) (b : tag u q y ∈ Γ) (c : tag u r y ∈ Γ) (e : tag u s x ∈ Γ)
    (j : S.lex r s ∈ Γ) : RPrv M P (100*typeSlot t+600) Γ (S.lex q p) := by
  have m : typeSlot (cell t)+6 ≤ M := by simp only [typeSlot]; omega
  refine RPrv.have' _ (Nat.le_trans (sz_Eqv r q) m)
    ((tagUnique u (by omega) c b).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (S.lexSize q s) (by omega)) ?_ ?_
  · let F := (S.ren (wk (cell t))).lex .z (.s s)
    have v (z : V h (cell t)) : F.atV z = S.lex z s := by
      rw [Form.atV,View.lexRen,View.renRen,S.renId (thenR (wk (cell t)) (plug z)) (fun _ => rfl)]; rfl
    have : dep F ≤ typeSlot t+160 := Nat.le_trans (dep_sz _) (View.lexSize _ _ _)
    rw [← v q]
    refine (eqMove F (x:=r) m (.head _) ?_).mono (by omega)
    rw [v]; exact .tail _ j
  refine RPrv.have' _ (Nat.le_trans (sz_Eqv s p) m)
    ((tagUnique u (by omega) (.tail _ (.tail _ e)) (.tail _ (.tail _ a))).mono (by omega)) ?_
  let F := (S.ren (wk (cell t))).lex (.s q) .z
  have v (z : V h (cell t)) : F.atV z = S.lex q z := by
    rw [Form.atV,View.lexRen,View.renRen,S.renId (thenR (wk (cell t)) (plug z)) (fun _ => rfl)]; rfl
  have : dep F ≤ typeSlot t+160 := Nat.le_trans (dep_sz _) (View.lexSize _ _ _)
  rw [← v p]
  refine (eqMove F (x:=s) m (.head _) ?_).mono (by omega)
  rw [v]; exact .tail _ (.head _)

private theorem taggedAnti (u : Le i t) (w : 7*typeSlot t+1000 ≤ M) (l : lin S.base ∈ Γ)
    (a : tag u p x ∈ Γ) (b : tag u q y ∈ Γ) (c : tag u r y ∈ Γ) (e : tag u s x ∈ Γ)
    (i : S.lex p q ∈ Γ) (j : S.lex r s ∈ Γ) : RPrv M P (100*typeSlot t+602) Γ (Eqv x y) := by
  have m : typeSlot (cell t)+6 ≤ M := by simp only [typeSlot]; omega
  refine RPrv.have' _ (Nat.le_trans (S.lexSize q p) (by omega))
    ((alignLex u w a b c e j).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (sz_Eqv p q) m)
    ((lexAnti w (.tail _ l) (.tail _ i) (.head _)).mono (by omega)) ?_
  exact (tagInjEq u (by omega) (.tail _ (.tail _ a)) (.tail _ (.tail _ b)) (.head _)).mono (by omega)

private theorem openCmp {x y : V h (pwr i)} {C : Form h} (u : typeSlot (pwr i) ≤ typeSlot t)
    (e : S.cmp x y ∈ Γ)
    (k : ∀ {g : Ctx} {Δ : Hyps g} (ρ : Ren h g) {p q : V g (cell t)},
      (∀ {A : Form h}, A ∈ Γ → A.ren ρ ∈ Δ) → tag (toLevel _ _ u) p (ρ x) ∈ Δ →
      tag (toLevel _ _ u) q (ρ y) ∈ Δ → (S.ren ρ).lex p q ∈ Δ → RPrv M P d Δ (C.ren ρ)) :
    RPrv M P (d+4) Γ C := by
  rw [View.cmp,dite_eq_left u] at e
  refine RPrv.exE e (.exE (.head _) (.andE (.head _) (.andE (.tail _ (.head _)) ?_)))
  simp only [Form.up,ren_ren,View.renRen]
  refine k _ ?_ (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.head _))
  intro A a
  rw [← ren_ren]
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (more_mem _ (.tail _ (more_mem _ a)))))))

/-- The parameter comparison is antisymmetric on every linear view.
    No minimum test or assumption that this is the maximal book is needed. -/
theorem cmpAnti (w : 7*typeSlot t+1000 ≤ M) (l : lin S.base ∈ Γ)
    (p : S.cmp x y ∈ Γ) (q : S.cmp y x ∈ Γ) : RPrv M P (500*typeSlot t+5000) Γ (Eqv x y) := by
  cases i with
  | n => exact .arith fun _ f => Nat.le_antisymm (f _ p) (f _ q)
  | pwr i =>
    by_cases u : typeSlot (pwr i) ≤ typeSlot t
    · refine RPrv.mono (d:=100*typeSlot t+610) ?_ (by omega)
      refine openCmp u p ?_
      intro _ _ ρ a b up i j k
      have q' := up q
      rw [View.cmpRen] at q'
      refine openCmp u q' ?_
      intro _ _ σ c e lift f g m
      have l' := lift (up l)
      have i' := lift i; have j' := lift j; have k' := lift k
      rw [tagRen] at i' j'
      rw [View.lexRen] at k'
      rw [linRen,linRen] at l'
      rw [Eqv_ren,Eqv_ren]
      exact taggedAnti _ w l' i' j' f g k' m
    · rw [View.cmp,dite_eq_right u] at p
      exact .arithF fun _ r => r _ p

#print axioms cmpAnti
end FiniteTypes.Birth
