-- maxilism | CC BY 4.0 for original contributions
import Refine

/- A coordinate may have more than one possible letter. A witness wins
   against every letter on the right, so comparisons still compose. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {i t : Lev} {M P : Nat} {Γ : Hyps h}

theorem viaMiddle (X Y Z : Form (t::g)) (T : Form (t::t::g))
    (ρ : Ren g h) (p q : V h t)
    (tr : (transitive T).ren ρ ∈ Γ)
    (a : (via X Y T).ren (put ρ p) ∈ Γ) (b : (via Y Z T).ren (put ρ q) ∈ Γ)
    (w : sz T ≤ M) : RPrv M P 21 Γ ((via X Z T).ren (put ρ p)) := by
  refine RPrv.andE (a:=X.ren (put ρ p)) (b:=(Form.all t (beats Y T)).ren (put ρ p)) a ?_
  refine RPrv.andE (a:=Y.ren (put ρ q)) (b:=(Form.all t (beats Z T)).ren (put ρ q))
    (.tail _ (.tail _ b)) ?_
  refine RPrv.have' (T.ren (put (put ρ p) q)) (by rwa [sz_ren]) ?_ ?_
  · exact (viaWin X Y T ρ p q (.tail _ (.tail _ (.tail _ (.tail _ a)))) (.head _)).mono (by decide)
  refine enterVia X Z T ρ p (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  refine chain T _ _ (.s q) _ ?_ (.tail _ (up₂ t (.head _))) ?_
  · exact .tail _ (up₀ t (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ tr))))))
  · exact viaWin Y Z T _ _ _
      (.tail _ (up₁ t (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b))))))) (.head _)

def dominates (X Y : Form (t::g)) (T : Form (t::t::g)) := Form.ex t (via X Y T)

theorem viaCompose (X Y Z : Form (t::h)) (T : Form (t::t::h))
    (tr : transitive T ∈ Γ) (a : dominates X Y T ∈ Γ) (b : dominates Y Z T ∈ Γ)
    (w : sz T ≤ M) : RPrv M P 24 Γ (dominates X Z T) := by
  rw [← renId (transitive T)] at tr
  rw [← renId (dominates X Y T)] at a
  rw [← renId (dominates Y Z T)] at b
  rw [← renId (dominates X Z T)]
  refine openEx (via X Y T) idR a ?_
  refine openEx (via Y Z T) (wk t) (.tail _ (up₀ t b)) ?_
  unfold Form.up
  rw [ren_ren,ren_ren]
  refine giveEx (via X Z T) (above t (wk t)) (.s .z) ?_
  refine viaMiddle X Y Z T _ _ .z ?_ (.tail _ (up₁ t (.head _))) (.head _) w
  exact .tail _ (up₀ t (.tail _ (up₀ t tr)))

theorem letterAt (C : Form (t::pwr i::g)) (T : Form (t::t::g))
    (ρ : Ren g h) (p q : V h (pwr i)) :
    (byLetter C T).ren (put (put ρ p) q) =
      dominates (C.ren (lift t (put ρ p))) (C.ren (lift t (put ρ q))) (T.ren (lift t (lift t ρ))) := by
  simp only [byLetter,dominates,via,beats,Form.all,Form.imp,Form.ren,ren_ren]
  congr 2
  · apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  · congr 5 <;> first | apply ren_ext | apply congrArg Form.neg; apply ren_ext
    all_goals intro j v <;>
      cases v with
      | z => rfl
      | s v => cases v with
        | z => rfl
        | s v => cases v <;> rfl

theorem allRen (A : Form (t::g)) (ρ : Ren g h) :
    (Form.all t A).ren ρ = .all t (A.ren (lift t ρ)) := rfl

theorem impRen (A B : Form g) (ρ : Ren g h) :
    (A.imp B).ren ρ = (A.ren ρ).imp (B.ren ρ) := rfl

theorem transRen (T : Form (t::t::g)) (ρ : Ren g h) :
    (transitive T).ren ρ = transitive (T.ren (lift t (lift t ρ))) := by
  simp only [transitive,across,allRen,impRen,Form.up,ren_ren]
  congr 3
  congr 1
  · congr 1 <;> apply ren_ext <;> intro j v <;>
      cases v with
      | z => rfl
      | s v => cases v <;> rfl

theorem letterTrans (C : Form (t::pwr i::h)) (T : Form (t::t::h))
    (tr : transitive T ∈ Γ) (w : sz T ≤ M) :
    RPrv M P 34 Γ (transitive (byLetter C T)) := by
  let s := pwr i
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.allI
  rw [acrossEq,letterAt,letterAt,letterAt]
  apply RPrv.impI
  apply RPrv.impI
  have e := more_mem s (more_mem s (more_mem s tr))
  unfold Form.up at e
  rw [ren_ren,ren_ren,transRen] at e
  exact viaCompose _ _ _ _ (.tail _ (.tail _ e)) (.tail _ (.head _)) (.head _)
    (by rwa [sz_ren])

#print axioms letterTrans
end FiniteTypes.Ordered
