-- maxilism | CC BY 4.0 for original contributions
import Coordinates

/- Lexicographic composition. The secondary comparison need only
   be transitive within a single tie class of the primary one. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g} {Δ : Hyps h}

def combine (L D : Form (t::t::g)) := L.conj ((L.ren exchange).imp D)

def tieBody (L D : Form (t::t::g)) :=
  (L.up t).imp (((L.ren exchange).up t).imp
    ((L.ren (lift t (lift t (wk t)))).imp (((L.ren exchange).ren (lift t (lift t (wk t)))).imp
      ((D.up t).imp ((D.ren (lift t (lift t (wk t)))).imp (D.ren (lift t (wk t))))))))

def ties (L D : Form (t::t::g)) :=
  Form.all t (.all t (.all t (tieBody L D)))

theorem combineRen (L D : Form (t::t::g)) (ρ : Ren g h) :
    binary (combine L D) ρ = combine (binary L ρ) (binary D ρ) := by
  have e : (L.ren exchange).ren (lift t (lift t ρ)) =
      (L.ren (lift t (lift t ρ))).ren exchange := by
    apply ren_two
    intro i v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  simp only [binary,combine,Form.ren,impRen,e]

theorem combineSize (L D : Form (t::t::g)) :
    sz (combine L D) ≤ max (sz L) (sz D) + 4 := by
  simp only [combine,sz,sz_imp,sz_ren]; omega

theorem tiesSize (L D : Form (t::t::g)) :
    sz (ties L D) ≤ max (max (sz L) (sz D)) (typeSlot t) + 40 := by
  simp only [ties,tieBody,sz_all,sz_imp,sz_up,sz_ren]; omega

theorem combineAdv (L D : Form (t::t::g)) :
    RPrv M P 9 Γ (advances L D (combine L D)) := by
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  exact RPrv.andI (.hyp (.tail _ (.head _))) (.hyp (.head _))

theorem combineAt (L D : Form (t::t::g)) (ρ : Ren g h) (p q : V h t) :
    (combine L D).ren (put (put ρ p) q) = (L.ren (put (put ρ p) q)).conj
      ((L.ren (put (put ρ q) p)).imp (D.ren (put (put ρ p) q))) := by
  simp only [combine,Form.ren,impRen,ren_ren]
  congr 2
  apply ren_ext
  intro i v
  cases v with
  | z => rfl
  | s v => cases v <;> rfl

theorem tieBodyEq (L D : Form (t::t::g)) :
    let ρ : Ren g (t::t::t::g) := thenR (wk t) (thenR (wk t) (wk t))
    let p : V (t::t::t::g) t := .s (.s .z)
    let q : V (t::t::t::g) t := .s .z
    let r : V (t::t::t::g) t := .z
    tieBody L D = (L.ren (put (put ρ p) q)).imp ((L.ren (put (put ρ q) p)).imp
      ((L.ren (put (put ρ q) r)).imp ((L.ren (put (put ρ r) q)).imp
        ((D.ren (put (put ρ p) q)).imp ((D.ren (put (put ρ q) r)).imp
          (D.ren (put (put ρ p) r))))))) := by
  intro ρ p q r
  simp only [tieBody,Form.up,ren_ren]
  have imp {a b c d : Form (t::t::t::g)} (e : a = b) (f : c = d) : a.imp c = b.imp d := by rw [e,f]
  repeat' apply imp
  all_goals
    apply ren_ext
    intro i v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl

private theorem useTie {a b c d x y z : Form h}
    (e : a.imp (b.imp (c.imp (d.imp (x.imp (y.imp z))))) ∈ Δ)
    (ab : a ∈ Δ) (ba : RPrv M P 9 Δ b) (bc : c ∈ Δ) (cb : RPrv M P 9 Δ d)
    (i : b.imp x ∈ Δ) (j : d.imp y ∈ Δ)
    (w : sz b ≤ M) (u : sz d ≤ M) : RPrv M P 14 Δ z := by
  refine RPrv.have' _ w (ba.mono (by decide)) ?_
  refine RPrv.have' _ u ((cb.thin fun _ h => .tail _ h).mono (by decide)) ?_
  refine RPrv.impE (.tail _ (.tail _ e)) (.hyp (.tail _ (.tail _ ab))) ?_
  refine RPrv.impE (.head _) (.hyp (.tail _ (.tail _ (.head _)))) ?_
  refine RPrv.impE (.head _) (.hyp (.tail _ (.tail _ (.tail _ (.tail _ bc))))) ?_
  refine RPrv.impE (.head _) (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  refine RPrv.impE (.head _) ?_ (RPrv.mp (.head _) ?_)
  · exact RPrv.mp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i))))))
      (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact RPrv.mp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ j)))))))
      (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem transCombine (L D : Form (t::t::g))
    (w : max (max (sz L) (sz D)) (typeSlot t) + 50 ≤ M)
    (tr : transitive L ∈ Γ) (e : ties L D ∈ Γ) :
    RPrv M P 100 Γ (transitive (combine L D)) := by
  let ρ : Ren g (t::t::t::g) := thenR (wk t) (thenR (wk t) (wk t))
  let p : V (t::t::t::g) t := .s (.s .z)
  let q : V (t::t::t::g) t := .s .z
  let r : V (t::t::t::g) t := .z
  have s := more_mem t (more_mem t (more_mem t tr))
  have f := more_mem t (more_mem t (more_mem t e))
  unfold Form.up at s f
  rw [ren_ren,ren_ren] at s f
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.allI
  refine openAll (.all t (.all t (tieBody L D))) ρ p f ?_
  refine openAll (.all t (tieBody L D)) (put ρ p) q (.head _) ?_
  refine openAll (tieBody L D) (put (put ρ p) q) r (.head _) ?_
  have ident : (tieBody L D).ren (put (put (put ρ p) q) r) = tieBody L D := by
    apply Form.ident
    intro i v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => cases v <;> rfl
  rw [ident,tieBodyEq,acrossEq,combineAt,combineAt,combineAt]
  apply RPrv.impI
  apply RPrv.impI
  refine RPrv.andE (.tail _ (.head _)) ?_
  refine RPrv.andE (.tail _ (.tail _ (.head _))) ?_
  refine RPrv.andI ?_ (RPrv.impI ?_)
  · refine chain L ρ p q r ?_ (.tail _ (.tail _ (.head _))) (.hyp (.head _))
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ s))))))))
  · refine (useTie ?_ (.tail _ (.tail _ (.tail _ (.head _)))) ?_ (.tail _ (.head _)) ?_
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _)))
      (by rw [sz_ren]; omega) (by rw [sz_ren]; omega)).mono (by decide)
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · refine chain L ρ q r p ?_ (.tail _ (.head _)) (.hyp (.head _))
      exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ s)))))))))
    · refine chain L ρ r p q ?_ (.head _) (.hyp (.tail _ (.tail _ (.tail _ (.head _)))))
      exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ s)))))))))

#print axioms combineAdv
#print axioms transCombine
end FiniteTypes.Ordered.High
