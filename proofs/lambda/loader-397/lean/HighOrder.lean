-- maxilism | CC BY 4.0 for original contributions
import Coordinates
import HighEq

/- A tie over two fibres recovers each individual value whenever the
   source fibre is single-valued. Both winners are drawn from their fibres. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g} {Δ : Hyps h}

def anti (T : Form (t::t::g)) : Form g :=
  .all t (.all t ((T.conj (T.ren exchange)).imp (Eqv .z (.s .z))))

def single (X : Form (t::g)) : Form g :=
  .all t (.all t ((X.up t).imp ((X.ren (keepArg t t)).imp (Eqv (.s .z) .z))))

theorem antiRen (T : Form (t::t::g)) (ρ : Ren g h) :
    (anti T).ren ρ = anti (T.ren (lift t (lift t ρ))) := by
  have e : (T.ren exchange).ren (lift t (lift t ρ)) =
      (T.ren (lift t (lift t ρ))).ren exchange := by
    apply ren_two
    intro i v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  simp only [anti,allRen,impRen,Eqv_ren,Form.ren,e]
  rfl

theorem singleRen (X : Form (t::g)) (ρ : Ren g h) :
    (single X).ren ρ = single (X.ren (lift t ρ)) := by
  have a : (X.up t).ren (lift t (lift t ρ)) = (X.ren (lift t ρ)).up t :=
    ren_two _ _ _ _ _ (by intros; rfl)
  have b : (X.ren (keepArg t t)).ren (lift t (lift t ρ)) =
      (X.ren (lift t ρ)).ren (keepArg t t) :=
    ren_two _ _ _ _ _ (by intro i v; cases v <;> rfl)
  simp only [single,allRen,impRen,Eqv_ren,a,b]
  rfl

theorem antiSize (T : Form (t::t::g)) :
    sz (anti T) ≤ max (typeSlot t) (sz T) + 18 := by
  have e := sz_Eqv (.z : V (t::t::g) t) (.s .z)
  simp only [anti,sz_all,sz_imp,sz,sz_ren]; omega

theorem singleSize (X : Form (t::g)) :
    sz (single X) ≤ max (typeSlot t) (sz X) + 18 := by
  have e := sz_Eqv (.s .z : V (t::t::g) t) .z
  simp only [single,sz_all,sz_imp,sz_up,sz_ren]; omega

theorem antiAt (T : Form (t::t::g)) (ρ : Ren g h) (p q : V h t)
    (a : (anti T).ren ρ ∈ Δ)
    (f : RPrv M P d Δ (T.ren (put (put ρ p) q)))
    (r : RPrv M P d Δ (T.ren (put (put ρ q) p))) :
    RPrv M P (d+6) Δ (Eqv q p) := by
  let b := (T.conj (T.ren exchange)).imp (Eqv .z (.s .z))
  have e : b.ren (put (put ρ p) q) =
      ((T.ren (put (put ρ p) q)).conj (T.ren (put (put ρ q) p))).imp (Eqv q p) := by
    have v : (T.ren exchange).ren (put (put ρ p) q) = T.ren (put (put ρ q) p) := by
      rw [ren_ren]
      apply ren_ext
      intro i x
      cases x with
      | z => rfl
      | s x => cases x <;> rfl
    simp only [b,impRen,Eqv_ren,Form.ren,v]
    rfl
  refine openAll (.all t b) ρ p a ?_
  refine openAll b (put ρ p) q (.head _) ?_
  rw [e]
  exact RPrv.mp (.head _) (RPrv.andI (f.thin fun _ i => .tail _ (.tail _ i))
    (r.thin fun _ i => .tail _ (.tail _ i)))

theorem singleAt (X : Form (t::g)) (ρ : Ren g h) (p q : V h t)
    (s : (single X).ren ρ ∈ Δ)
    (a : X.ren (put ρ p) ∈ Δ) (b : X.ren (put ρ q) ∈ Δ) :
    RPrv M P 7 Δ (Eqv p q) := by
  let c := (X.up t).imp ((X.ren (keepArg t t)).imp (Eqv (.s .z) .z))
  have e : c.ren (put (put ρ p) q) =
      (X.ren (put ρ p)).imp ((X.ren (put ρ q)).imp (Eqv p q)) := by
    simp only [c,impRen,Eqv_ren,Form.up,ren_ren]
    congr 2
    exact ren_ext _ _ _ (by intro i v; cases v <;> rfl)
  refine openAll (.all t c) ρ p s ?_
  refine openAll c (put ρ p) q (.head _) ?_
  rw [e]
  refine RPrv.impE (.head _) (.hyp (.tail _ (.tail _ a))) ?_
  exact .mp (.head _) (.hyp (.tail _ (.tail _ (.tail _ b))))

theorem transferTied (X Y : Form (t::g)) (T : Form (t::t::g)) (ρ : Ren g h)
    (p q v : V h t) (w : typeSlot t + 6 ≤ M) (a : (anti T).ren ρ ∈ Δ)
    (e : (via X Y T).ren (put ρ p) ∈ Δ) (f : (via Y X T).ren (put ρ q) ∈ Δ)
    (s : (single X).ren ρ ∈ Δ) (u : X.ren (put ρ v) ∈ Δ) :
    RPrv M P (2*sz Y+18) Δ (Y.ren (put ρ v)) := by
  have l (x y : V h t) : sz (Eqv x y) ≤ M := Nat.le_trans (sz_Eqv x y) w
  refine RPrv.andE (a:=X.ren (put ρ p)) (b:=(Form.all t (beats Y T)).ren (put ρ p)) e ?_
  refine RPrv.andE (a:=Y.ren (put ρ q)) (b:=(Form.all t (beats X T)).ren (put ρ q))
    (.tail _ (.tail _ f)) ?_
  refine RPrv.have' _ (l q p) ?_ ?_
  · refine (antiAt T ρ p q (.tail _ (.tail _ (.tail _ (.tail _ a)))) (d:=4) ?_ ?_).mono (by omega)
    · exact viaWin X Y T _ _ _ (.tail _ (.tail _ (.tail _ (.tail _ e)))) (.head _)
    · exact viaWin Y X T _ _ _ (.tail _ (.tail _ (.tail _ (.tail _ f)))) (.tail _ (.tail _ (.head _)))
  refine RPrv.have' _ (l p v) ?_ ?_
  · exact (singleAt X ρ p v (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ s)))))
      (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ u)))))).mono (by omega)
  refine RPrv.have' _ (l q v) ((eqTrans (.tail _ (.head _)) (.head _)).mono (by omega)) ?_
  have k := dep_sz (Y.ren (lift t ρ))
  rw [sz_ren] at k
  rw [← inst Y ρ v]
  refine (eqMove (x:=q) (y:=v) (Y.ren (lift t ρ)) w (.head _) ?_).mono (by omega)
  rw [inst]
  exact .tail _ (.tail _ (.tail _ (.head _)))

theorem transferValue (X Y : Form (t::g)) (T : Form (t::t::g)) (v : V g t)
    (w : typeSlot t + 6 ≤ M)
    (a : anti T ∈ Γ) (e : dominates X Y T ∈ Γ) (f : dominates Y X T ∈ Γ)
    (s : single X ∈ Γ) (h : X.atV v ∈ Γ) :
    RPrv M P (2*sz Y+20) Γ (Y.atV v) := by
  have hp (Z : Form (t::g)) : Z.atV v = Z.ren (put idR v) :=
    ren_ext _ _ _ (by intro i x; cases x <;> rfl)
  rw [hp X] at h
  rw [hp Y]
  rw [← renId (anti T)] at a
  rw [← renId (dominates X Y T)] at e
  rw [← renId (dominates Y X T)] at f
  rw [← renId (single X)] at s
  refine openEx (via X Y T) idR e ?_
  refine openEx (via Y X T) (wk t) (.tail _ (up₀ t f)) ?_
  rw [under₁,under₁]
  refine transferTied X Y T _ (.s .z) .z _ w ?_
    (.tail _ (up₁ t (.head _))) (.head _) ?_ ?_
  · exact .tail _ (up₀ t (.tail _ (up₀ t a)))
  · exact .tail _ (up₀ t (.tail _ (up₀ t s)))
  · exact .tail _ (up₁ t (.tail _ (up₁ t h)))

#print axioms transferValue
end FiniteTypes.Ordered.High
