-- maxilism | CC BY 4.0
import ErB

/-! The type that J gives to a term, up to conversion: `Ty e t T C`. Stability under substitution and reduction, and
    what it says about applications. Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
variable {G G' G'' : List Kind} {κ a b : Kind} {e e' : Cl} {t u A T : Tm} {σ τ : Sk}

/-- Types of the terms that Loader's lambda rule makes from kinds: Π … Π □. They have no denotation. -/
inductive Ex : Tm → Prop where
  | box : Ex .box
  | pi {A T : Tm} : Ex T → Ex (.pi A T)
theorem Ex.none (h : Ex T) : ∀ {e : Cl} {o : Out (gk e)}, ¬ Er e T o := by
  induction h with
  | box => intro e o p; cases p
  | pi _ ih => intro e o p; cases p with | pi11 _ q => exact ih q | pi12 _ q => exact ih q | pi21 _ q => exact ih q | pi22 _ q => exact ih q

theorem Ex.sub (h : Ex T) : ∀ (s : Nat → Tm), Ex (T.sub s) := by
  induction h with | box => exact fun _ => .box | pi _ ih => exact fun s => .pi (ih _)
theorem Ex.red (h : Ex T) : ∀ {T' : Tm}, Red T T' → Ex T' := by
  induction h with
  | box => intro _ r; cases r
  | pi h ih => intro _ r; cases r with | pi1 _ r => exact .pi h | pi2 _ r => exact .pi (ih r)
theorem Ex.reds (h : Ex T) {T' : Tm} (r : Reds T T') : Ex T' := by
  induction r with | refl => exact h | step r _ ih => exact ih (h.red r)

inductive TyX : (e : Cl) → Tm → Tm → Con (gk e) .st → Prop where
  | base {e : Cl} {t : Tm} {σ : Sk} {K : Con (σ.er::gk e) .st} {C : Con (gk e) .st} : Er e t (.knd σ K) → Conv (.all σ.er K.el) C → TyX e t .box C
  | ex1 {e : Cl} {A A' t T : Tm} {CA CA' : Con (gk e) Sk.st.er} {C C' : Con (gk e) .st} : Er e A (.con .st CA) → Er e A' (.con .st CA') → Conv CA CA' →
      TyX (none::e) t T C → Conv (.fn false CA C) C' → TyX e (.lam A t) (.pi A' T) C'
  | ex2 {e : Cl} {A A' t T : Tm} {σ : Sk} {KA KA' : Con (σ.er::gk e) .st} {C : Con (σ.er::gk e) .st} {C' : Con (gk e) .st} :
      Er e A (.knd σ KA) → Er e A' (.knd σ KA') → Conv KA KA' →
      TyX (some σ::e) t T C → Conv (.all σ.er (.fn false KA C)) C' → TyX e (.lam A t) (.pi A' T) C'
/-- C is the type of t : T in J: the value of T for an object t, K[F] for a constructor with value F. -/
inductive Ty (e : Cl) (t T : Tm) (C : Con (gk e) .st) : Prop where
  | obj {C' : Con (gk e) Sk.st.er} : Er e T (.con .st C') → Conv C' C → Ty e t T C
  | con {σ : Sk} {K : Con (σ.er::gk e) .st} {D : Con (gk e) σ.er} : Er e T (.knd σ K) → Er e t (.con σ D) → Conv (K.inst D) C → Ty e t T C
  | ex : TyX e t T C → Ty e t T C

theorem TyX.ex {C : Con (gk e) .st} (p : TyX e t T C) : Ex T := by
  induction p with | base => exact .box | ex1 _ _ _ _ _ ih => exact .pi ih | ex2 _ _ _ _ _ ih => exact .pi ih
theorem TyX.conv {C C' : Con (gk e) .st} (p : TyX e t T C) (c : Conv C C') : TyX e t T C' := by
  cases p with
  | base h h' => exact .base h (h'.trans c)
  | ex1 h1 h2 h3 h4 h5 => exact .ex1 h1 h2 h3 h4 (h5.trans c)
  | ex2 h1 h2 h3 h4 h5 => exact .ex2 h1 h2 h3 h4 (h5.trans c)
theorem Ty.conv {C C' : Con (gk e) .st} (p : Ty e t T C) (c : Conv C C') : Ty e t T C' := by
  cases p with
  | obj h h' => exact .obj h (h'.trans c)
  | con h1 h2 h3 => exact .con h1 h2 (h3.trans c)
  | ex h => exact .ex (h.conv c)

/-! ### Substitution -/
/-- θ gives the values of the terms that s puts for constructor variables. -/
def SubOk (e e' : Cl) (s : Nat → Tm) (θ : CSub (gk e) (gk e')) : Prop := ∀ i σ X, look e i = some ⟨σ,X⟩ → Er e' (s i) (.con σ (θ _ X))
theorem SubOk.ob {s : Nat → Tm} {θ : CSub (gk e) (gk e')} (h : SubOk e e' s θ) : SubOk (none::e) (none::e') (Tm.ups s) θ := fun i σ X p => by
  cases i with | zero => cases p | succ i => exact (h i σ X p).up1
theorem SubOk.cn {s : Nat → Tm} {θ : CSub (gk e) (gk e')} (h : SubOk e e' s θ) (τ : Sk) : SubOk (some τ::e) (some τ::e') (Tm.ups s) (θ.lift τ.er) := fun i σ X p => by
  cases i with
  | zero => cases p; exact .var rfl
  | succ i =>
    obtain ⟨⟨σ',X'⟩,h1,h2⟩ := Option.map_eq_some_iff.mp p
    cases h2; exact (h i _ _ h1).up2 τ
theorem Er.subs {o : Out (gk e)} (p : Er e t o) {s : Nat → Tm} {θ : CSub (gk e) (gk e')} (h : SubOk e e' s θ) : Er e' (t.sub s) (o.sub θ) := p.sub θ h
theorem TyX.sub {C : Con (gk e) .st} (p : TyX e t T C) : ∀ {e' : Cl} {s : Nat → Tm} {θ : CSub (gk e) (gk e')}, SubOk e e' s θ → TyX e' (t.sub s) (T.sub s) (C.sub θ) := by
  induction p with
  | base h c => intro e' s θ k; exact .base (h.subs k) (c.sub θ)
  | ex1 h1 h2 c _ c' ih => intro e' s θ k; exact .ex1 (h1.subs k) (h2.subs k) (c.sub θ) (ih k.ob) (c'.sub θ)
  | ex2 h1 h2 c _ c' ih => intro e' s θ k; exact .ex2 (h1.subs k) (h2.subs k) (c.sub _) (ih (k.cn _)) (c'.sub θ)
theorem Ty.sub {C : Con (gk e) .st} (p : Ty e t T C) {s : Nat → Tm} {θ : CSub (gk e) (gk e')} (k : SubOk e e' s θ) : Ty e' (t.sub s) (T.sub s) (C.sub θ) := by
  cases p with
  | obj h c => exact .obj (h.subs k) (c.sub θ)
  | con h h' c => have c' := c.sub θ; rw [Con.inst_sub] at c'; exact .con (h.subs k) (h'.subs k) c'
  | ex h => exact .ex (h.sub k)
theorem Tm.ren_eq (t : Tm) (ρ : Nat → Nat) : t.ren ρ = t.sub fun i => .var (ρ i) := by
  have := Tm.sub_var (t.ren ρ); rwa [Tm.ren_sub,eq_comm] at this
theorem Ty.up1 {C : Con (gk e) .st} (p : Ty e t T C) : Ty (none::e) t.up T.up C := by
  have r := p.sub (e':=none::e) (s:=fun i => .var (i+1)) (θ:=fun _ X => .var X) (fun i σ X h => .var h)
  rw [Con.sub_var,← Tm.ren_eq t Nat.succ,← Tm.ren_eq T Nat.succ] at r; exact r
theorem Ty.up2 {C : Con (gk e) .st} (p : Ty e t T C) (τ : Sk) : Ty (some τ::e) t.up T.up (C.wk τ.er) := by
  have r := p.sub (e':=some τ::e) (s:=fun i => .var (i+1)) (θ:=fun _ X => .var (.s X)) (fun i σ X h => .var (by simp only [look,h]; rfl))
  rw [← Con.ren_eq,← Tm.ren_eq t Nat.succ,← Tm.ren_eq T Nat.succ] at r; exact r
theorem SubOk.one (u : Tm) : SubOk (none::e) e (Tm.push u .var) (fun _ X => .var X) := fun i σ X h => by
  cases i with | zero => cases h | succ i => exact .var h
theorem SubOk.two {D : Con (gk e) σ.er} (q : Er e u (.con σ D)) : SubOk (some σ::e) e (Tm.push u .var) (CSub.one D) := fun i τ X h => by
  cases i with
  | zero => cases h; exact q
  | succ i =>
    obtain ⟨⟨σ',X'⟩,h1,h2⟩ := Option.map_eq_some_iff.mp h
    cases h2; exact .var h1

/-! ### Reduction -/
theorem TyX.redt {C : Con (gk e) .st} (p : TyX e t T C) : ∀ {t' : Tm}, Red t t' → TyX e t' T C := by
  induction p with
  | base h c => intro t' r; obtain ⟨_,h',k⟩ := h.red r; cases k with | knd k => exact .base h' (k.symm.el.all.trans c)
  | ex1 h1 h2 c h c' ih =>
    intro t' r
    cases r with
    | lam1 _ r => obtain ⟨_,h',k⟩ := h1.red r; cases k with | con k => exact .ex1 h' h2 (k.symm.trans c) h ((k.symm.fn (.refl _)).trans c')
    | lam2 _ r => exact .ex1 h1 h2 c (ih r) c'
  | ex2 h1 h2 c h c' ih =>
    intro t' r
    cases r with
    | lam1 _ r => obtain ⟨_,h',k⟩ := h1.red r; cases k with | knd k => exact .ex2 h' h2 (k.symm.trans c) h ((k.symm.fn (.refl _)).all.trans c')
    | lam2 _ r => exact .ex2 h1 h2 c (ih r) c'
theorem TyX.redT {C : Con (gk e) .st} (p : TyX e t T C) : ∀ {T' : Tm}, Red T T' → TyX e t T' C := by
  induction p with
  | base h c => intro t' r; cases r
  | ex1 h1 h2 c h c' ih =>
    intro t' r
    cases r with
    | pi1 _ r => obtain ⟨_,h',k⟩ := h2.red r; cases k with | con k => exact .ex1 h1 h' (c.trans k) h c'
    | pi2 _ r => exact .ex1 h1 h2 c (ih r) c'
  | ex2 h1 h2 c h c' ih =>
    intro t' r
    cases r with
    | pi1 _ r => obtain ⟨_,h',k⟩ := h2.red r; cases k with | knd k => exact .ex2 h1 h' (c.trans k) h c'
    | pi2 _ r => exact .ex2 h1 h2 c (ih r) c'
theorem Ty.redt {C : Con (gk e) .st} (p : Ty e t T C) {t' : Tm} (r : Red t t') : Ty e t' T C := by
  cases p with
  | obj h c => exact .obj h c
  | con h h' c => obtain ⟨_,q,k⟩ := h'.red r; cases k with | con k => exact .con h q (((Conv.refl _).inst k.symm).trans c)
  | ex h => exact .ex (h.redt r)
theorem Ty.redT {C : Con (gk e) .st} (p : Ty e t T C) {T' : Tm} (r : Red T T') : Ty e t T' C := by
  cases p with
  | obj h c => obtain ⟨_,q,k⟩ := h.red r; cases k with | con k => exact .obj q (k.symm.trans c)
  | con h h' c => obtain ⟨_,q,k⟩ := h.red r; cases k with | knd k => exact .con q h' ((k.symm.inst (.refl _)).trans c)
  | ex h => exact .ex (h.redT r)
theorem Ty.reds {C : Con (gk e) .st} (p : Ty e t T C) {t' T' : Tm} (r : Reds t t') (r' : Reds T T') : Ty e t' T' C := by
  have a : Ty e t' T C := by
    clear r'; induction r with | refl => exact p | step r _ ih => exact ih (p.redt r)
  clear p r; induction r' with | refl => exact a | step r _ ih => exact ih (a.redT r)
theorem reds_beta {A s u t' : Tm} (r : Reds (.app (.lam A s) u) t') (h : Normal t') : Reds (s.inst u) t' := by
  generalize e : Tm.app (.lam A s) u = v at r
  induction r generalizing A s u with
  | refl => subst e; exact absurd (.beta A s u) (h _)
  | step r r' ih =>
    subst e; cases r with
    | beta => exact r'
    | app1 _ r => cases r with
      | lam1 _ r => exact ih h rfl
      | lam2 _ r => exact .step (r.sub _) (ih h rfl)
    | app2 _ r => exact (reds_inst s (.step r (.refl _))).trans (ih h rfl)

/-! ### Applications -/
/-- The J-type of an application. Either t has a plain arrow type, or an intersection over constructors X of arrows; then
    u denotes a constructor D that is put for X. -/
theorem Ty.app {A B : Tm} {Ct Cu : Con (gk e) .st} (p : Ty e t (.pi A B) Ct) (q : Ty e u A Cu) (nt : Ct.nf = true) (nu : Cu.nf = true) :
    (∃ C, Ct = .fn false Cu C ∧ ∀ {t' T' : Tm}, NF (.app t u) t' → Reds (B.inst u) T' → Ty e t' T' C) ∨
    ∃ (σ : Sk) (KA CB : Con (σ.er::gk e) .st) (K : Con (σ.er::gk e) .st) (D : Con (gk e) σ.er), Ct = .all σ.er (.fn false KA CB) ∧ Er e A (.knd σ K) ∧ Er e u (.con σ D) ∧
      Conv (KA.inst D) Cu ∧ ∀ {t' T' : Tm}, NF (.app t u) t' → Reds (B.inst u) T' → Ty e t' T' (CB.inst D) := by
  -- the type of u when A is a type, or a kind
  have ty : ∀ {CA : Con (gk e) Sk.st.er}, Er e A (.con .st CA) → Conv CA Cu := fun {CA} h => by
    cases q with
    | obj h' c => cases h.det h'; exact c
    | con h' _ _ => cases h.det h'
    | ex h' => exact absurd h h'.ex.none
  have kd : ∀ {σ : Sk} {KA : Con (σ.er::gk e) .st}, Er e A (.knd σ KA) → ∃ D : Con (gk e) σ.er, Er e u (.con σ D) ∧ Conv (KA.inst D) Cu := fun {σ KA} h => by
    cases q with
    | obj h' _ => cases h.det h'
    | con h' q c => cases h.det h'; exact ⟨_,q,c⟩
    | ex h' => exact absurd h h'.ex.none
  cases p with
  | obj h c =>
    cases h with
    | @pi11 _ _ _ CA CB hA hB =>
      obtain ⟨A',B',rfl,c1,c2⟩ := c.fn_inv nt
      simp only [Con.nf,Bool.and_eq_true] at nt
      obtain rfl := nf_unique (c1.symm.trans (ty hA)) nt.1 nu
      exact .inl ⟨B',rfl,fun _ r' => Ty.reds (.obj (hB.inst1 u) c2) (.refl _) r'⟩
    | @pi21 _ _ _ σ KA CB hA hB =>
      obtain ⟨N,rfl,c0⟩ := c.all_inv nt
      obtain ⟨A',B',rfl,c1,c2⟩ := c0.fn_inv nt
      obtain ⟨D,hD,c3⟩ := kd hA
      exact .inr ⟨σ,A',B',KA,D,rfl,hA,hD,(c1.symm.inst (.refl _)).trans c3,fun _ r' => Ty.reds (.obj (hB.inst2 hD) (c2.inst (.refl _))) (.refl _) r'⟩
  | @con σ0 K0 Dt h ht c =>
    cases h with
    | @pi12 _ _ _ τ CA K hA hB =>
      have c : Conv (.fn false CA (K.inst Dt)) Ct := by
        have e0 : (kob CA K).inst Dt = .fn false CA (K.inst Dt) := by
          simp only [kob,Con.inst,Con.sub]; exact congrArg (Con.fn false · _) (CA.wk_inst Dt)
        rw [← e0]; exact c
      obtain ⟨A',B',rfl,c1,c2⟩ := c.fn_inv nt
      simp only [Con.nf,Bool.and_eq_true] at nt
      obtain rfl := nf_unique (c1.symm.trans (ty hA)) nt.1 nu
      exact .inl ⟨B',rfl,fun r r' => Ty.reds (.con (hB.inst1 u) (.app1 ht) c2) r.1 r'⟩
    | @pi22 _ _ _ σ τ KA K hA hB =>
      let δ : CSub (τ.er::σ.er::gk e) (σ.er::gk e) := fun
        | _, .z => .app (Con.wk σ.er Dt) (.var .z)
        | _, .s X => .var X
      have c : Conv (.all σ.er (.fn false KA (K.sub δ))) Ct := by
        have e0 : (kar KA K).inst Dt = .all σ.er (.fn false KA (K.sub δ)) := by
          simp only [kar,Con.inst,Con.sub]
          congr 2
          · rw [Con.ren_sub]
            refine Eq.trans ?_ KA.sub_var
            congr 1; exact CSub.ext fun κ X => by cases X <;> rfl
          · rw [Con.sub_sub]
            congr 1; exact CSub.ext fun κ X => by
              cases X with
              | z => rfl
              | s X => cases X <;> rfl
        rw [← e0]; exact c
      obtain ⟨N,rfl,c0⟩ := c.all_inv nt
      obtain ⟨A',B',rfl,c1,c2⟩ := c0.fn_inv nt
      obtain ⟨D,hD,c3⟩ := kd hA
      refine .inr ⟨σ,A',B',KA,D,rfl,hA,hD,(c1.symm.inst (.refl _)).trans c3,fun r r' => Ty.reds (.con (hB.inst2 hD) (.app2 ht hD) ?_) r.1 r'⟩
      have e1 : (K.sub ((CSub.one D).lift τ.er)).inst (.app Dt D) = (K.sub δ).inst D := by
        rw [Con.inst,Con.inst,Con.sub_sub,Con.sub_sub]
        congr 1; exact CSub.ext fun κ X => by
          cases X with
          | z => simp only [CSub.lift,Con.sub,CSub.one,δ]; exact congrArg (Con.app · D) (Dt.wk_inst D).symm
          | s X => cases X with
            | z => simp only [CSub.lift,CSub.one,Con.sub,δ]; exact D.wk_inst _
            | s X => rfl
      exact cast (congrArg (Conv · _) e1.symm) (c2.inst (.refl D))
  | ex h =>
    cases h with
    | @ex1 _ A0 _ s _ CA CA' C _ h1 h2 c0 hs c =>
      obtain ⟨A',B',rfl,c1,c2⟩ := c.fn_inv nt
      simp only [Con.nf,Bool.and_eq_true] at nt
      obtain rfl := nf_unique (c1.symm.trans (c0.trans (ty h2))) nt.1 nu
      refine .inl ⟨B',rfl,fun r r' => Ty.reds (.ex ?_) (reds_beta r.1 r.2) r'⟩
      have k := (TyX.conv (e:=none::e) (C':=B') hs c2).sub (SubOk.one u)
      rw [Con.sub_var] at k; exact k
    | @ex2 _ A0 _ s _ σ KA KA' C _ h1 h2 c0 hs c =>
      obtain ⟨N,rfl,c'⟩ := c.all_inv nt
      obtain ⟨A',B',rfl,c1,c2⟩ := c'.fn_inv nt
      obtain ⟨D,hD,c3⟩ := kd h2
      exact .inr ⟨σ,A',B',KA',D,rfl,h2,hD,((c1.symm.trans c0).inst (.refl _)).trans c3,
        fun r r' => Ty.reds (.ex ((TyX.conv (e:=some σ::e) (C':=B') hs c2).sub (SubOk.two hD))) (reds_beta r.1 r.2) r'⟩
/-- The value of an application that is a constructor. -/
theorem Ty.app_im {A B : Tm} {Ct : Con (gk e) .st} (p : Ty e t (.pi A B) Ct) {T' : Tm} (r : Reds (B.inst u) T') {K : Con (σ.er::gk e) .st} (h : Er e T' (.knd σ K))
    (hu : ∀ {o : Out (gk e)}, Er e A o → ∃ Cu, Ty e u A Cu) :
    (∃ (K' : Con ((Sk.ob σ).er::gk e) .st) (D : Con (gk e) (Sk.ob σ).er), Er e (.pi A B) (.knd (.ob σ) K') ∧ Er e t (.con (.ob σ) D)) ∨
    ∃ (τ : Sk) (K' : Con ((Sk.ar τ σ).er::gk e) .st) (KA : Con (τ.er::gk e) .st) (D : Con (gk e) (Sk.ar τ σ).er) (Du : Con (gk e) τ.er),
      Er e (.pi A B) (.knd (.ar τ σ) K') ∧ Er e t (.con (.ar τ σ) D) ∧ Er e A (.knd τ KA) ∧ Er e u (.con τ Du) := by
  have kd : ∀ {σ : Sk} {KA : Con (σ.er::gk e) .st}, Er e A (.knd σ KA) → ∃ D : Con (gk e) σ.er, Er e u (.con σ D) := fun {σ KA} h => by
    obtain ⟨_,q⟩ := hu h
    cases q with
    | obj h' _ => cases h.det h'
    | con h' q c => cases h.det h'; exact ⟨_,q⟩
    | ex h' => exact absurd h h'.ex.none
  cases p with
  | obj h' c =>
    cases h' with
    | pi11 hA hB => obtain ⟨_,q,k⟩ := (hB.inst1 u).reds r; cases k; cases h.det q
    | pi21 hA hB => obtain ⟨D,hD⟩ := kd hA; obtain ⟨_,q,k⟩ := (hB.inst2 hD).reds r; cases k; cases h.det q
  | con h' ht c =>
    cases h' with
    | pi12 hA hB => obtain ⟨_,q,k⟩ := (hB.inst1 u).reds r; cases k; cases h.det q; exact .inl ⟨_,_,.pi12 hA hB,ht⟩
    | pi22 hA hB => obtain ⟨D,hD⟩ := kd hA; obtain ⟨_,q,k⟩ := (hB.inst2 hD).reds r; cases k; cases h.det q; exact .inr ⟨_,_,_,_,_,.pi22 hA hB,ht,hA,hD⟩
  | ex h' => cases h'.ex with | pi hB => exact absurd h ((hB.sub _).reds r).none
end FiniteTypes
