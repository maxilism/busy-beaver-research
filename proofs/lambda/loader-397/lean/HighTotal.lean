-- maxilism | CC BY 4.0 for original contributions
import HighUnion
import HighEq

/- A minimum on the subclass containing precisely two given points
   compares them, even when they coincide. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t k : Lev} {M P : Nat} {Γ : Hyps g} {Δ : Hyps h}

def totalOn (A : Form (t::g)) (L : Form (t::t::g)) :=
  Form.all t (.all t ((A.up t).imp ((A.ren (keepArg t t)).imp (L.or (L.ren exchange)))))

theorem totalOnSize (A : Form (t::g)) (L : Form (t::t::g)) :
    sz (totalOn A L) ≤ max (max (sz A) (sz L)) (typeSlot t) + 15 := by
  simp only [totalOn,sz_all,sz_imp,sz_up,sz_or,sz_ren]
  omega

private def comparable (L : Form (t::t::g)) (ρ : Ren g h) (x y : V h t) :=
  (L.ren (put (put ρ x) y)).or (L.ren (put (put ρ y) x))

private theorem bump (L : Form (t::t::g)) (ρ : Ren g h) (x y : V h t) (k : Lev) :
    (comparable L ρ x y).up k = comparable L (above k ρ) (.s x) (.s y) := by
  change ((L.ren (put (put ρ x) y)).up k).or ((L.ren (put (put ρ y) x)).up k) = _
  rw [under₂,under₂]
  rfl

private theorem winEq (A : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h)
    (Z : V h (pwr t)) (p x y : V h t) (w : max (sz L) (typeSlot t) + 6 ≤ M)
    (e : (first (members A) (binary L (wk (pwr t)))).ren (put (put ρ Z) p) ∈ Δ)
    (a : (members A).ren (put (put ρ Z) y) ∈ Δ) (b : Eqv p x ∈ Δ) :
    RPrv M P (2*sz L+11) Δ (L.ren (put (put ρ x) y)) := by
  have r : (binary L (wk (pwr t))).ren (put (put (put ρ Z) p) y) =
      L.ren (put (put ρ p) y) := by
    unfold binary
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  let f := L.ren (put (lift t ρ) (.s y))
  have u (z : V h t) : f.atV z = L.ren (put (put ρ z) y) := by
    unfold f Form.atV
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have l : dep f ≤ sz L := by
    have := dep_sz f
    unfold f at *
    rwa [sz_ren] at this
  refine RPrv.have' (f.atV p) (by rw [u,sz_ren]; omega) ?_ ?_
  · rw [u,← r]
    exact (win _ _ _ _ _ e a).mono (by omega)
  · rw [← u]
    exact (eqMove f (by omega) (.tail _ b) (.head _)).mono (by omega)

private theorem compareAt (A : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h)
    (Z : V h (pwr t)) (p x y : V h t) (w : max (max (sz A) (sz L)) (typeSlot t) + 9 ≤ M)
    (e : (first (members A) (binary L (wk (pwr t)))).ren (put (put ρ Z) p) ∈ Δ)
    (s : Db Z x y ∈ Δ)
    (a : (members A).ren (put (put ρ Z) x) ∈ Δ)
    (b : (members A).ren (put (put ρ Z) y) ∈ Δ) :
    RPrv M P (2*sz L+16) Δ (comparable L ρ x y) := by
  have w' : sz ((Eqv p x).or (Eqv p y)) ≤ M := by
    have i := sz_Eqv p x
    have j := sz_Eqv p y
    rw [sz_or]; omega
  refine RPrv.have' _ w' ?_ (RPrv.orE (.head _) (RPrv.orL ?_) (RPrv.orR ?_))
  · have m := inClass (M:=M) (P:=P) _ _ _ _ e
    simp only [members,Form.ren,dropSlot] at m
    have q : RPrv M P 3 Δ (.mem Z p) := by
      refine RPrv.have' ((A.ren (put ρ p)).conj (.mem Z p)) ?_ (m.mono (by decide)) ?_
      · simp only [sz,sz_ren]; omega
      · exact RPrv.andE (.head _) (.hyp (.tail _ (.head _)))
    have r := RPrv.setE (S:=Z) (a:=(Eqv .z (.s x)).or (Eqv .z (.s y))) s p q
    rw [db_at] at r
    exact r.mono (by omega)
  · exact winEq A L ρ Z p x y (by omega) (.tail _ (.tail _ e))
      (.tail _ (.tail _ b)) (.head _)
  · exact winEq A L ρ Z p y x (by omega) (.tail _ (.tail _ e))
      (.tail _ (.tail _ a)) (.head _)

private theorem compareDb (A : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h)
    (Z : V h (pwr t)) (x y : V h t) (w : max (max (sz A) (sz L)) (typeSlot t) + 50 ≤ M)
    (e : (allMin A L).ren ρ ∈ Δ)
    (s : Db Z x y ∈ Δ)
    (a : A.ren (put ρ x) ∈ Δ) (b : A.ren (put ρ y) ∈ Δ) :
    RPrv M P (2*sz L+23) Δ (comparable L ρ x y) := by
  let X := members A
  let K := binary L (wk (pwr t))
  let F := first X K
  have l (p : V h t) : sz (X.ren (put (put ρ Z) p)) ≤ M := by
    simp only [X,members,sz_ren,sz]; omega
  refine RPrv.have' _ (l x) ?_ ?_
  · simp only [X,members,Form.ren,dropSlot]
    refine RPrv.andI (.hyp a) ?_
    refine RPrv.setI (a:=(Eqv .z (.s x)).or (Eqv .z (.s y))) s x ?_
    rw [db_at]
    exact RPrv.orL ((eqRefl _).mono (by omega))
  refine RPrv.have' _ (l y) ?_ ?_
  · simp only [X,members,Form.ren,dropSlot]
    refine RPrv.andI (.hyp (.tail _ b)) ?_
    refine RPrv.setI (a:=(Eqv .z (.s x)).or (Eqv .z (.s y))) (.tail _ s) y ?_
    rw [db_at]
    exact RPrv.orR ((eqRefl _).mono (by omega))
  refine openAll (minimum X K) ρ Z (.tail _ (.tail _ e)) ?_
  refine RPrv.impE (a:=(Form.ex t X).ren (put ρ Z)) (b:=(Form.ex t F).ren (put ρ Z))
    (.head _) (giveEx X (put ρ Z) x (.hyp (.tail _ (.tail _ (.head _))))) ?_
  refine openEx F (put ρ Z) (.head _) ?_
  have f : F.ren (put (above t (put ρ Z)) .z) =
      F.ren (put (put (above t ρ) (.s Z)) .z) := by
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  rw [f,bump]
  refine compareAt A L _ (.s Z) .z _ _ (by omega) (.head _) ?_ ?_ ?_
  · have u := more_mem t s
    rw [Form.up,Db_ren] at u
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ u))))
  · rw [← under₂]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [← under₂]
    exact .tail _ (.tail _ (.tail _ (.head _)))

private theorem comparePair (A : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h)
    (x y : V h t) (w : max (max (sz A) (sz L)) (typeSlot t) + 50 ≤ M)
    (e : (allMin A L).ren ρ ∈ Δ)
    (a : A.ren (put ρ x) ∈ Δ) (b : A.ren (put ρ y) ∈ Δ) :
    RPrv M P (2*sz L+24) Δ (comparable L ρ x y) := by
  let f : Form (t::h) := (Eqv .z (.s x)).or (Eqv .z (.s y))
  have low : Low (typeSlot t) f := by
    refine ⟨[t,t], (Eqv .z (.s (.s .z))).or (Eqv .z (.s .z)),
      put (put (fun {_} (u : V [] _) => nomatch u) x) y, ?_, ?_⟩
    · simp only [high]; omega
    · simp only [Form.or,Form.ren,Eqv_ren]; rfl
  refine RPrv.collectI f low ?_ ?_
  · have u := sz_Eqv (.z : V (t::h) t) (.s x)
    have v := sz_Eqv (.z : V (t::h) t) (.s y)
    unfold f
    rw [sz_or]; omega
  · have r : setDef f = Db .z (.s x) (.s y) := by
      simp only [setDef,f,Form.or,Form.ren,Eqv_ren]; rfl
    rw [r,bump]
    exact compareDb A L _ .z _ _ w (.tail _ (up₀ (pwr t) e)) (.head _)
      (.tail _ (up₁ (pwr t) a)) (.tail _ (up₁ (pwr t) b))

theorem totalFromMin (A : Form (t::g)) (L : Form (t::t::g))
    (w : max (max (sz A) (sz L)) (typeSlot t) + 50 ≤ M)
    (a : allMin A L ∈ Γ) : RPrv M P (2*sz L+100) Γ (totalOn A L) := by
  let ρ : Ren g (t::t::g) := thenR (wk t) (wk t)
  have e : L.or (L.ren exchange) = comparable L ρ (.s .z) .z := by
    have r : L.ren (put (put ρ (.s .z)) .z) = L := by
      apply Form.ident
      intro k v
      cases v with
      | z => rfl
      | s v => cases v <;> rfl
    unfold comparable
    rw [r]; rfl
  have p : A.up t = A.ren (put ρ (.s .z)) :=
    ren_ext _ _ _ (by intro k v; cases v <;> rfl)
  have q : A.ren (keepArg t t) = A.ren (put ρ .z) :=
    ren_ext _ _ _ (by intro k v; cases v <;> rfl)
  apply RPrv.allI
  apply RPrv.allI
  rw [p,q,e]
  apply RPrv.impI
  apply RPrv.impI
  have f := more_mem t (more_mem t a)
  rw [Form.up,Form.up,ren_ren] at f
  exact (comparePair A L ρ _ _ w (.tail _ (.tail _ f)) (.tail _ (.head _)) (.head _)).mono
    (by omega)

#print axioms totalFromMin
end FiniteTypes.Ordered.High
