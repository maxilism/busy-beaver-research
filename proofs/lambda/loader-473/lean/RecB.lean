-- maxilism | CC BY 4.0
import Rec

/-! The rules for the axiom, weakening, variables, λ and Π of Loader's calculus preserve the invariant, with new bounds s'
    and 2W. The application rule is in RecC.lean. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Loader
variable {G G' G'' : List Kind} {κ a b : Kind} {e e' : Cl} {t u A T : Tm} {σ τ : Sk}

/-- Room for one rule: Y bounds the cost of normalizing one substitution. -/
structure Stp (s W s' : Nat) : Prop where
  big : 1000 ≤ s
  w1 : 1 ≤ W
  ws : 100*W ≤ s
  room : 500*(fgh (2*W+3) s*fgh (2*W+3) s) ≤ s'
theorem Stp.num {s W s' : Nat} (h : Stp s W s') : s ≤ fgh (2*W+3) s ∧ 500*(s*s) ≤ s' ∧ 500000*fgh (2*W+3) s ≤ s' ∧ 500000*s ≤ s' ∧ s ≤ s' := by
  have g := fgh_ge (2*W+3) s
  have r := h.room; have b := h.big
  have a1 := Nat.mul_le_mul g g
  have a2 := Nat.mul_le_mul_right (fgh (2*W+3) s) (show 1000 ≤ fgh (2*W+3) s by omega)
  exact ⟨g,by omega,by omega,by omega,by omega⟩

/-- The raw term □ has every type el (all κ K.el). -/
theorem J.boxq {m : Nat} {E : List (Con G .st)} (K : Con (κ::G) .st) (h : 8*(K.m+100*κ.w)+2000 ≤ m) : J m 2 G E .box (Con.all κ K.el).el :=
  .elall (.gen (.box K (by simp only [Con.m]; omega)) (by simp only [Con.m]; omega)) (by simp only [Con.m]; omega)
theorem nstar : Normal .star := fun _ r => by cases r
theorem nbox : Normal .box := fun _ r => by cases r
theorem nvar (i : Nat) : Normal (.var i) := fun _ r => by cases r

theorem inv_ax {s W : Nat} (h : 10000 ≤ s) (w1 : 1 ≤ W) : Inv s W [] .star .box := by
  have hs : Er [] .star (.knd .st (.el (.var .z))) := .star
  refine .mk (r:=.star) (q:=.box) (C:=.all .st (Con.el (.el (.var .z)))) .nil nstar nbox (.ex (.base hs (.refl _))) rfl (by show max 1 (max (max 1 1) (max 1 1)) ≤ W; omega) (fun σ K D h => by cases h)
    ?_ ?_ (.refl _) (.refl _) (by show 1 ≤ s; omega) (by show 1 ≤ s; omega)
  · exact .deep (.gen (.star (.var .z) (by simp only [Con.m,Kind.w]; omega)) (by simp only [Con.m,Kind.w]; omega)) (by omega : 1 ≤ s)
  · exact .deep (J.boxq (E:=[]) (.el (.var .z)) (by simp only [Con.m,Kind.w]; omega)) (by omega)

theorem inv_weak {s W s' : Nat} {Γ : List Tm} {S : Tm} (h : Stp s W s') (p : Inv s W Γ t T) (q : Inv s W Γ A S) (hS : sort S = true) : Inv s' (2*W) (A::Γ) t.up T.up := by
  obtain ⟨_,_,n3,n4,n5⟩ := h.num; have b := h.big
  obtain ⟨e',E',c',_,_,_,_,h'⟩ := q.entry hS
  cases p with
  | @mk e E C r q c n n' ty nf kw im j j' rt rT z z' =>
    cases c.ctx.symm.trans c'.ctx
    have z1 := size_up2 r; have z2 := size_up2 q
    rcases h' with ⟨CA,cA,_⟩|⟨σ,KA,cA,_⟩
    · refine .mk (cA.mono n5 (by omega)) n.up n'.up ty.up1 nf (by omega) ?_ (((j.up n5 (Nat.le_refl _)).weak _).up (Nat.le_refl _) (by omega))
        (((j'.up n5 (Nat.le_refl _)).weak _).up (Nat.le_refl _) (by omega)) (rt.ren _) (rT.ren _) (by omega) (by omega)
      intro σ K D h1 h2
      cases ty with
      | obj h _ => cases h.up1.det h1
      | con h h3 _ => cases h.up1.det h1; cases h3.up1.det h2; have := im _ _ _ h h3; exact ⟨by omega,by omega⟩
      | ex h => exact absurd h1 (h.ex.sub _ |> fun k => by rw [← Tm.ren_eq T Nat.succ] at k; exact k.none)
    · refine .mk (cA.mono n5 (by omega)) n.up n'.up (ty.up2 σ) (by rw [Con.wk,Con.nf_ren]; exact nf) (by rw [Con.wk,Con.kw_ren]; omega) ?_
        ((((j.up n5 (Nat.le_refl _)).ren _).weak _).up (Nat.le_refl _) (by omega))
        ((((j'.up n5 (Nat.le_refl _)).ren _).weak _).up (Nat.le_refl _) (by omega)) (rt.ren _) (rT.ren _) (by omega) (by omega)
      intro τ K D h1 h2
      cases ty with
      | obj h _ => cases (h.up2 σ).det h1
      | con h h3 _ =>
        cases (h.up2 σ).det h1; cases (h3.up2 σ).det h2; have := im _ _ _ h h3
        rw [Con.m_ren,Con.kw_ren]; exact ⟨by omega,by omega⟩
      | ex h => exact absurd h1 (h.ex.sub _ |> fun k => by rw [← Tm.ren_eq T Nat.succ] at k; exact k.none)

theorem inv_var {s W s' : Nat} {Γ : List Tm} {S : Tm} (h : Stp s W s') (q : Inv s W Γ A S) (hS : sort S = true) : Inv s' (2*W) (A::Γ) (.var 0) A.up := by
  obtain ⟨_,_,n3,n4,n5⟩ := h.num; have b := h.big; have ws := h.ws
  obtain ⟨e,E,_,n,a,r,z,⟨CA,cA,hA,k,j⟩|⟨σ,KA,cA,hA,k,k',j⟩⟩ := q.entry hS
  · have z1 := size_up2 a
    have l := j.le; simp only [Con.m] at l
    exact .mk (r:=.var 0) (q:=a.up) (cA.mono n5 (by omega)) (nvar 0) n.up (.obj hA.up1 (.refl _)) (hA.nf n).1 (by omega) (fun σ K D h1 => by cases hA.up1.det h1)
      (.deep (.var rfl (by omega)) (Nat.zero_le _)) (((j.up n5 (Nat.le_refl _)).weak _).up (Nat.le_refl _) (by omega)) (.refl _) (r.ren _) (by show 1 ≤ s'; omega) (by omega)
  · have z1 := size_up2 a
    have l := j.le; simp only [Con.m] at l
    have hz : Er (some σ::e) (.var 0) (.con σ (.var .z)) := .var rfl
    have hu := hA.up2 σ
    refine .mk (r:=.var 0) (q:=a.up) (cA.mono n5 (by omega)) (nvar 0) n.up (.con hu hz (by rw [show (Con.ren (CRen.lift σ.er fun _ X => .s X) KA).inst (.var .z) = KA from KA.inst_z]; exact .refl _))
      (hA.nf n).1 (by omega) ?_ (.deep (.var rfl (by omega)) (Nat.zero_le _)) (((j.up n5 (Nat.le_refl _)).open.weak _).up (Nat.le_refl _) (by omega))
      (.refl _) (r.ren _) (by show 1 ≤ s'; omega) (by omega)
    intro τ K D h1 h2
    cases hu.det h1; cases hz.det h2
    simp only [Con.m,Con.kw]; exact ⟨by omega,by omega⟩

theorem kob_inst (CA : Con G .st) (K : Con (κ::G) .st) (D : Con G κ) : (kob CA K).inst D = .fn false CA (K.inst D) := by
  simp only [kob,Con.inst,Con.sub]; exact congrArg (Con.fn false · _) (CA.wk_inst D)
/-- The kind of functions on a kind, at an abstraction. -/
theorem kar_lam (KA : Con (a::G) .st) (K : Con (b::a::G) .st) (D : Con (a::G) b) : Conv ((kar KA K).inst (.lam D)) (.all a (.fn false KA (K.inst D))) := by
  simp only [kar,Con.inst,Con.sub]
  refine (Conv.fn ?_ ?_).all
  · rw [Con.ren_sub]
    refine cast (congrArg (Conv · KA) ?_) (Conv.refl KA)
    refine Eq.trans KA.sub_var.symm ?_
    congr 1; exact CSub.ext fun κ X => by cases X <;> rfl
  · rw [Con.sub_sub]
    let D' : Con (a::G) b := .app (Con.wk a (.lam D)) (.var .z)
    have e : K.inst D' = K.sub (fun κ X => Con.sub (CSub.lift a (CSub.one (.lam D))) (appS a b κ X)) := by
      rw [Con.inst]; congr 1; exact CSub.ext fun κ X => by
        cases X with | z => rfl | s X => cases X <;> rfl
    rw [← e]
    refine (Conv.refl K).inst ((Conv.beta _ _).trans ?_)
    rw [show (Con.ren (CRen.lift a fun _ X => .s X) D).inst (.var .z) = D from D.inst_z]; exact .refl _

theorem inv_lam {s W s' : Nat} {Γ : List Tm} (h : Stp s W s') (p : Inv s W (A::Γ) t T) : Inv s' (2*W) Γ (.lam A t) (.pi A T) := by
  obtain ⟨_,_,n3,n4,n5⟩ := h.num; have b := h.big; have ws := h.ws; have w1 := h.w1
  cases p with
  | @mk e E C r q c n n' ty nf kw im j j' rt rT z z' =>
    have l := j'.le; simp only [Con.m] at l
    have J1 := j.up n5 (Nat.le_refl s); have J2 := j'.up n5 (Nat.le_refl s)
    cases c with
    | @ob _ e E _ a CA c nA hA kA ra za ja =>
      have la := ja.le; simp only [Con.m] at la
      have JA := ja.up n5 (Nat.le_refl s)
      have nfA := (hA.nf nA).1
      refine .mk (r:=.lam a r) (q:=.pi a q) (C:=.fn false CA C) (c.mono n5 (by omega)) (nA.lam n) (nA.pi n') ?_ (by simp only [Con.nf]; simp only [Out.nf] at nfA; rw [nfA,nf]; rfl)
        (by simp only [Con.kw]; omega) ?_ (.deep (.lam JA J1 (by simp only [Con.m]; omega)) (by omega)) (.deep (.pi JA J2 (by simp only [Con.m]; omega)) (by omega))
        (.lam ra rt) (.pi ra rT) (by simp only [Tm.size]; omega) (by simp only [Tm.size]; omega)
      · cases ty with
        | obj h c => exact .obj (.pi11 hA h) (.fn (.refl _) c)
        | con h h' c => exact .con (.pi12 hA h) (.lam1 hA h') (by rw [show (kob CA _).inst _ = _ from kob_inst CA _ _]; exact .fn (.refl _) c)
        | ex h => exact .ex (.ex1 hA hA (.refl _) h (.refl _))
      · intro σ K D h1 h2
        cases h1 with
        | pi12 hA' hT => cases h2 with
          | lam1 _ ht => have := im _ _ _ hT ht; exact ⟨by omega,by omega⟩
        | pi22 hA' _ => cases hA.det hA'
    | @cn _ e E _ a σ KA c nA hA kA kσ ra za ja =>
      have la := ja.le; simp only [Con.m] at la
      have JA := ja.up n5 (Nat.le_refl s)
      have nfA := (hA.nf nA).1
      refine .mk (r:=.lam a r) (q:=.pi a q) (C:=.all σ.er (.fn false KA C)) (c.mono n5 (by omega)) (nA.lam n) (nA.pi n') ?_ (by simp only [Con.nf]; simp only [Out.nf] at nfA; rw [nfA,nf]; rfl)
        (by simp only [Con.kw]; omega) ?_ ((J.lam2 JA J1 (by simp only [Con.m]; omega)).up (Nat.le_refl _) (by omega)) ((J.pi2 JA J2 (by simp only [Con.m]; omega)).up (Nat.le_refl _) (by omega))
        (.lam ra rt) (.pi ra rT) (by simp only [Tm.size]; omega) (by simp only [Tm.size]; omega)
      · cases ty with
        | obj h c => exact .obj (.pi21 hA h) (Conv.fn (.refl _) c).all
        | con h h' c => exact .con (.pi22 hA h) (.lam2 hA h') ((kar_lam KA _ _).trans (Conv.fn (.refl _) c).all)
        | ex h => exact .ex (.ex2 hA hA (.refl _) h (.refl _))
      · intro τ K D h1 h2
        cases h1 with
        | pi12 hA' hT => cases hA.det hA'
        | pi22 hA' hT => cases hA.det hA'; cases h2 with
          | @lam2 _ _ _ _ _ _ C _ ht =>
            have := im _ _ _ hT ht; have := C.w_kw
            simp only [Con.m,Con.kw]; exact ⟨by omega,by omega⟩

theorem inv_pi {s W s' : Nat} {Γ : List Tm} {S : Tm} (h : Stp s W s') (p : Inv s W (A::Γ) t S) (hS : sort S = true) : Inv s' (2*W) Γ (.pi A t) S := by
  obtain ⟨_,n2,n3,n4,n5⟩ := h.num; have b := h.big; have ws := h.ws; have w1 := h.w1
  have hs : S = .star ∨ S = .box := by simpa [sort] using hS
  cases p with
  | @mk e E C r q c n n' ty nf kw im j j' rt rT z z' =>
    have l := j'.le; simp only [Con.m] at l
    have J1 := j.up n5 (Nat.le_refl s)
    rcases hs with rfl|rfl
    · obtain ⟨CB,hB,rfl⟩ := ty.star n nf
      simp only [Con.kw,Con.m,Con.nf] at kw l nf
      cases c with
      | @ob _ e E _ a CA c nA hA kA ra za ja =>
        have la := ja.le; simp only [Con.m] at la
        have JA := ja.up n5 (Nat.le_refl s)
        have nP := nA.pi n
        have hP := Er.pi11 hA hB; have nfP := (hP.nf nP).1; simp only [Out.nf] at nfP
        refine .mk (r:=.pi a r) (q:=.star) (C:=Con.el (.fn false CA CB)) (c.mono n5 (by omega)) nP nstar (.con .star hP (.refl _)) (by simp only [Con.nf] at nfP ⊢; rw [nfP]; rfl)
          (by simp only [Con.kw]; omega) (fun σ K D h1 h2 => by cases h1; cases hP.det h2; simp only [Con.m,Con.kw]; exact ⟨by omega,by omega⟩)
          (.deep (.pi JA J1 (by simp only [Con.m]; omega)) (by omega)) (.deep (.star _ (by simp only [Con.m]; omega)) (Nat.zero_le _)) (.pi ra rt) (.refl _)
          (by simp only [Tm.size]; omega) (by show 1 ≤ s'; omega)
      | @cn _ e E _ a σ KA c nA hA kA kσ ra za ja =>
        have la := ja.le; simp only [Con.m] at la
        have JA := ja.up n5 (Nat.le_refl s)
        have nP := nA.pi n
        have hP := Er.pi21 hA hB; have nfP := (hP.nf nP).1; simp only [Out.nf] at nfP
        refine .mk (r:=.pi a r) (q:=.star) (C:=Con.el (.all σ.er (.fn false KA CB))) (c.mono n5 (by omega)) nP nstar (.con .star hP (.refl _)) (by simp only [Con.nf] at nfP ⊢; rw [nfP]; rfl)
          (by simp only [Con.kw]; omega) (fun σ K D h1 h2 => by cases h1; cases hP.det h2; simp only [Con.m,Con.kw]; exact ⟨by omega,by omega⟩)
          ((J.pi2 JA J1 (by simp only [Con.m]; omega)).up (Nat.le_refl _) (by omega)) (.deep (.star _ (by simp only [Con.m]; omega)) (Nat.zero_le _)) (.pi ra rt) (.refl _)
          (by simp only [Tm.size]; omega) (by show 1 ≤ s'; omega)
    · obtain ⟨τ,K,hK,rfl⟩ := ty.box n nf
      simp only [Con.kw,Con.m,Con.nf] at kw l nf
      cases c with
      | @ob _ e E _ a CA c nA hA kA ra za ja =>
        have la := ja.le; simp only [Con.m] at la
        have JA := ja.up n5 (Nat.le_refl s)
        have nP := nA.pi n
        have hP := Er.pi12 hA hK; have nfP := (hP.nf nP).1; simp only [Out.nf] at nfP
        have e1 : (kob CA K).m = CA.m+K.m+100 := by simp only [kob,Con.m,Con.m_ren]
        have e2 : (kob CA K).kw = max CA.kw K.kw := by simp only [kob,Con.kw,Con.kw_ren]
        refine .mk (r:=.pi a r) (q:=.box) (C:=.all τ.er (kob CA K).el) (c.mono n5 (by omega)) nP nbox (.ex (.base hP (.refl _))) (by simp only [Con.nf]; rw [nfP]; rfl)
          (by simp only [Con.kw,e2]; omega) (fun σ K D h1 => by cases h1)
          ((J.kob JA J1 (by simp only [Con.m,e1]; omega)).up (Nat.le_refl _) (by omega)) ((J.boxq _ (by omega)).up (Nat.le_refl _) (by omega)) (.pi ra rt) (.refl _)
          (by simp only [Tm.size]; omega) (by show 1 ≤ s'; omega)
      | @cn _ e E _ a σ KA c nA hA kA kσ ra za ja =>
        have la := ja.le; simp only [Con.m] at la
        have JA := ja.up n5 (Nat.le_refl s)
        have nP := nA.pi n
        have hP := Er.pi22 hA hK; have nfP := (hP.nf nP).1; simp only [Out.nf] at nfP
        have e1 := kar_m (s:=s) (W:=W) (KA:=KA) (K:=K) (by omega) (by omega) kσ (by omega) ws
        have e2 := kar_kw (W:=W) (KA:=KA) (K:=K) kA (by omega) kσ (by omega)
        have ss := Nat.mul_le_mul_right s b
        refine .mk (r:=.pi a r) (q:=.box) (C:=.all (Sk.ar σ τ).er (kar KA K).el) (c.mono n5 (by omega)) nP nbox (.ex (.base hP (.refl _))) (by simp only [Con.nf]; rw [nfP]; rfl)
          (by simp only [Con.kw,Kind.w]; omega) (fun σ K D h1 => by cases h1)
          ((J.kar JA J1 (by simp only [Con.m,Kind.w]; omega) (by omega)).up (Nat.le_refl _) (by omega)) ((J.boxq _ (by simp only [Kind.w]; omega)).up (Nat.le_refl _) (by omega)) (.pi ra rt) (.refl _)
          (by simp only [Tm.size]; omega) (by show 1 ≤ s'; omega)
end FiniteTypes
