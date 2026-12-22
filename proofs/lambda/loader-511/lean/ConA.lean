-- maxilism | CC BY 4.0
import Judg

/-! Constructors: substitution algebra, conversion without costs, confluence, uniqueness of normal forms.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
variable {G G' G'' : List Kind} {κ a b : Kind}

/-! ### Substitution algebra -/
theorem CRen.ext {θ θ' : CRen G G'} (e : ∀ κ X, θ κ X = θ' κ X) : θ = θ' := funext fun κ => funext fun X => e κ X
theorem CSub.ext {θ θ' : CSub G G'} (e : ∀ κ X, θ κ X = θ' κ X) : θ = θ' := funext fun κ => funext fun X => e κ X
theorem Con.ren_ren (C : Con G κ) (θ : CRen G G') (η : CRen G' G'') : (C.ren θ).ren η = C.ren fun _ X => η _ (θ _ X) := by
  have l : ∀ {G G' G'' : List Kind} (θ : CRen G G') (η : CRen G' G'') (a : Kind),
      (fun κ X => η.lift a κ (θ.lift a κ X)) = CRen.lift a fun κ X => η κ (θ κ X) :=
    fun θ η a => CRen.ext fun κ X => by cases X <;> rfl
  induction C generalizing G' G'' with
  | var X => rfl
  | lam C ih => simp only [Con.ren,ih,l]
  | app C D p q => simp only [Con.ren,p,q]
  | fn q A B p q => simp only [Con.ren,p,q]
  | all κ C ih => simp only [Con.ren,ih,l]
theorem Con.ren_sub (C : Con G κ) (θ : CRen G G') (η : CSub G' G'') : (C.ren θ).sub η = C.sub fun _ X => η _ (θ _ X) := by
  have l : ∀ {G G' G'' : List Kind} (θ : CRen G G') (η : CSub G' G'') (a : Kind),
      (fun κ X => η.lift a κ (θ.lift a κ X)) = CSub.lift a fun κ X => η κ (θ κ X) :=
    fun θ η a => CSub.ext fun κ X => by cases X <;> rfl
  induction C generalizing G' G'' with
  | var X => rfl
  | lam C ih => simp only [Con.ren,Con.sub,ih,l]
  | app C D p q => simp only [Con.ren,Con.sub,p,q]
  | fn q A B p q => simp only [Con.ren,Con.sub,p,q]
  | all κ C ih => simp only [Con.ren,Con.sub,ih,l]
theorem Con.sub_ren (C : Con G κ) (θ : CSub G G') (η : CRen G' G'') : (C.sub θ).ren η = C.sub fun _ X => (θ _ X).ren η := by
  have l : ∀ {G G' G'' : List Kind} (θ : CSub G G') (η : CRen G' G'') (a : Kind),
      (fun κ X => (θ.lift a κ X).ren (η.lift a)) = CSub.lift a fun κ X => (θ κ X).ren η :=
    fun θ η a => CSub.ext fun κ X => by
      cases X with | z => rfl | s X => simp only [CSub.lift,Con.wk,Con.ren_ren]; rfl
  induction C generalizing G' G'' with
  | var X => rfl
  | lam C ih => simp only [Con.ren,Con.sub,ih,l]
  | app C D p q => simp only [Con.ren,Con.sub,p,q]
  | fn q A B p q => simp only [Con.ren,Con.sub,p,q]
  | all κ C ih => simp only [Con.ren,Con.sub,ih,l]
theorem Con.sub_sub (C : Con G κ) (θ : CSub G G') (η : CSub G' G'') : (C.sub θ).sub η = C.sub fun _ X => (θ _ X).sub η := by
  have l : ∀ {G G' G'' : List Kind} (θ : CSub G G') (η : CSub G' G'') (a : Kind),
      (fun κ X => (θ.lift a κ X).sub (η.lift a)) = CSub.lift a fun κ X => (θ κ X).sub η :=
    fun θ η a => CSub.ext fun κ X => by
      cases X with | z => rfl | s X => simp only [CSub.lift,Con.wk,Con.ren_sub,Con.sub_ren]
  induction C generalizing G' G'' with
  | var X => rfl
  | lam C ih => simp only [Con.sub,ih,l]
  | app C D p q => simp only [Con.sub,p,q]
  | fn q A B p q => simp only [Con.sub,p,q]
  | all κ C ih => simp only [Con.sub,ih,l]
theorem CSub.lift_var (a : Kind) : CSub.lift a (fun _ X => .var X : CSub G G) = fun _ X => .var X :=
  CSub.ext fun κ X => by cases X <;> rfl
theorem Con.sub_var (C : Con G κ) : C.sub (fun _ X => .var X) = C := by
  induction C with
  | var X => rfl
  | lam C ih => simp only [Con.sub,CSub.lift_var,ih]
  | app C D p q => simp only [Con.sub,p,q]
  | fn q A B p q => simp only [Con.sub,p,q]
  | all κ C ih => simp only [Con.sub,CSub.lift_var,ih]
/-- A renaming is a substitution. -/
theorem Con.ren_eq (C : Con G κ) (θ : CRen G G') : C.ren θ = C.sub fun _ X => .var (θ _ X) := by
  have := Con.sub_var (C.ren θ); rwa [Con.ren_sub,eq_comm] at this
theorem Con.ren_id (C : Con G κ) : C.ren (fun _ X => X) = C := by rw [Con.ren_eq]; exact C.sub_var
theorem Con.wk_inst (C : Con G κ) (D : Con G a) : (C.wk a).inst D = C := by
  rw [Con.inst,Con.wk,Con.ren_sub]; exact C.sub_var
theorem Con.inst_sub (C : Con (a::G) κ) (D : Con G a) (θ : CSub G G') : (C.inst D).sub θ = (C.sub (θ.lift a)).inst (D.sub θ) := by
  rw [Con.inst,Con.inst,Con.sub_sub,Con.sub_sub]
  congr 1; exact CSub.ext fun κ X => by
    cases X with
    | z => rfl
    | s X => simp only [CSub.one,CSub.lift,Con.sub]; exact ((θ _ X).wk_inst (D.sub θ)).symm
theorem Con.inst_ren (C : Con (a::G) κ) (D : Con G a) (θ : CRen G G') : (C.inst D).ren θ = (C.ren (θ.lift a)).inst (D.ren θ) := by
  rw [Con.inst,Con.inst,Con.sub_ren,Con.ren_sub]
  congr 1; exact CSub.ext fun κ X => by cases X <;> rfl
/-- A variable bound at once: C[z] is C. -/
theorem Con.inst_z (C : Con (a::G) κ) : (C.ren (CRen.lift a fun _ X => .s X)).inst (.var .z) = C := by
  rw [Con.inst,Con.ren_sub]
  refine Eq.trans ?_ C.sub_var
  congr 1; exact CSub.ext fun κ X => by cases X <;> rfl

/-! ### Conversion without costs -/
def Conv (C D : Con G κ) : Prop := ∃ n, Cv n C D
namespace Conv
variable {C C' D D' E : Con G κ}
theorem refl (C : Con G κ) : Conv C C := ⟨_,.refl C⟩
theorem symm (p : Conv C D) : Conv D C := let ⟨_,p⟩ := p; ⟨_,p.symm⟩
theorem trans (p : Conv C D) (q : Conv D E) : Conv C E := let ⟨_,p⟩ := p; let ⟨_,q⟩ := q; ⟨_,p.trans q⟩
theorem beta (C : Con (a::G) b) (D : Con G a) : Conv (.app (.lam C) D) (C.inst D) := ⟨_,.beta C D⟩
theorem lam {C C' : Con (a::G) b} (p : Conv C C') : Conv (.lam C) (.lam C') := let ⟨_,p⟩ := p; ⟨_,p.lam⟩
theorem app {C C' : Con G (.ar a b)} {D D' : Con G a} (p : Conv C C') (q : Conv D D') : Conv (.app C D) (.app C' D') :=
  let ⟨_,p⟩ := p; let ⟨_,q⟩ := q; ⟨_,p.app q⟩
theorem fn {q : Bool} {C C' D D' : Con G .st} (p : Conv C C') (r : Conv D D') : Conv (.fn q C D) (.fn q C' D') :=
  let ⟨_,p⟩ := p; let ⟨_,r⟩ := r; ⟨_,.fn q p r⟩
theorem all {C C' : Con (κ::G) .st} (p : Conv C C') : Conv (.all κ C) (.all κ C') := let ⟨_,p⟩ := p; ⟨_,.all κ p⟩
theorem el {C C' : Con G .st} (p : Conv C C') : Conv C.el C'.el := p.fn p
theorem sub {C C' : Con G κ} (p : Conv C C') (θ : CSub G G') : Conv (C.sub θ) (C'.sub θ) := by
  obtain ⟨n,p⟩ := p
  induction p generalizing G' with
  | refl => exact .refl _
  | symm _ ih => exact (ih θ).symm
  | trans _ _ p q => exact (p θ).trans (q θ)
  | mono _ _ ih => exact ih θ
  | beta C D => rw [Con.inst_sub]; exact .beta _ _
  | lam _ ih => exact .lam (ih _)
  | app _ _ p q => exact .app (p θ) (q θ)
  | fn q _ _ p r => exact .fn (p θ) (r θ)
  | all κ _ ih => exact .all (ih _)
theorem ren {C C' : Con G κ} (p : Conv C C') (θ : CRen G G') : Conv (C.ren θ) (C'.ren θ) := by
  rw [Con.ren_eq,Con.ren_eq]; exact p.sub _
theorem inst {C C' : Con (a::G) κ} {D D' : Con G a} (p : Conv C C') (q : Conv D D') : Conv (C.inst D) (C'.inst D') :=
  (beta C D).symm.trans ((p.lam.app q).trans (beta C' D'))
end Conv

/-! ### Normal constructors -/
def Con.isLam : {G : List Kind} → {κ : Kind} → Con G κ → Bool
  | _, _, .lam _ => true
  | _, _, _ => false
def Con.nf : {G : List Kind} → {κ : Kind} → Con G κ → Bool
  | _, _, .var _ => true
  | _, _, .lam C => C.nf
  | _, _, .app C D => !C.isLam && C.nf && D.nf
  | _, _, .fn _ A B => A.nf && B.nf
  | _, _, .all _ C => C.nf
theorem Con.isLam_ren (C : Con G κ) (θ : CRen G G') : (C.ren θ).isLam = C.isLam := by cases C <;> rfl
theorem Con.nf_ren (C : Con G κ) (θ : CRen G G') : (C.ren θ).nf = C.nf := by
  induction C generalizing G' with
  | var => rfl
  | lam C ih => exact ih _
  | app C D p q => simp only [Con.ren,Con.nf,Con.isLam_ren,p,q]
  | fn q A B p q => simp only [Con.ren,Con.nf,p,q]
  | all κ C ih => exact ih _

/-! ### Confluence by complete developments -/
inductive Par : {G : List Kind} → {κ : Kind} → Con G κ → Con G κ → Prop where
  | var {G : List Kind} {κ : Kind} (X : CV G κ) : Par (.var X) (.var X)
  | lam {G : List Kind} {a b : Kind} {C C' : Con (a::G) b} : Par C C' → Par (.lam C) (.lam C')
  | app {G : List Kind} {a b : Kind} {C C' : Con G (.ar a b)} {D D' : Con G a} : Par C C' → Par D D' → Par (.app C D) (.app C' D')
  | fn {G : List Kind} (q : Bool) {A A' B B' : Con G .st} : Par A A' → Par B B' → Par (.fn q A B) (.fn q A' B')
  | all {G : List Kind} (κ : Kind) {C C' : Con (κ::G) .st} : Par C C' → Par (.all κ C) (.all κ C')
  | beta {G : List Kind} {a b : Kind} {C C' : Con (a::G) b} {D D' : Con G a} : Par C C' → Par D D' → Par (.app (.lam C) D) (C'.inst D')
theorem Par.refl (C : Con G κ) : Par C C := by
  induction C with
  | var X => exact .var X
  | lam C ih => exact .lam ih
  | app C D p q => exact .app p q
  | fn q A B p r => exact .fn q p r
  | all κ C ih => exact .all κ ih
theorem Par.ren {C C' : Con G κ} (p : Par C C') (θ : CRen G G') : Par (C.ren θ) (C'.ren θ) := by
  induction p generalizing G' with
  | var X => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ p q => exact .app (p θ) (q θ)
  | fn q _ _ p r => exact .fn q (p θ) (r θ)
  | all κ _ ih => exact .all κ (ih _)
  | beta _ _ p q => rw [Con.inst_ren]; exact .beta (p _) (q _)
theorem Par.sub {C C' : Con G κ} (p : Par C C') {θ θ' : CSub G G'} (h : ∀ κ X, Par (θ κ X) (θ' κ X)) : Par (C.sub θ) (C'.sub θ') := by
  have l : ∀ {G G' : List Kind} {θ θ' : CSub G G'} (h : ∀ κ X, Par (θ κ X) (θ' κ X)) (a κ : Kind) (X : CV (a::G) κ), Par (θ.lift a κ X) (θ'.lift a κ X) :=
    fun h a κ X => by cases X with | z => exact .var _ | s X => exact (h _ X).ren _
  induction p generalizing G' with
  | var X => exact h _ X
  | lam _ ih => exact .lam (ih (l h _))
  | app _ _ p q => exact .app (p h) (q h)
  | fn q _ _ p r => exact .fn q (p h) (r h)
  | all κ _ ih => exact .all κ (ih (l h _))
  | beta _ _ p q => rw [Con.inst_sub]; exact .beta (p (l h _)) (q h)
theorem Par.inst {C C' : Con (a::G) κ} {D D' : Con G a} (p : Par C C') (q : Par D D') : Par (C.inst D) (C'.inst D') :=
  p.sub fun κ X => by cases X with | z => exact q | s X => exact .var X
/-- C₁ D₁, contracted if C₁ is an abstraction. -/
def appB : {G : List Kind} → {a b : Kind} → Con G (.ar a b) → Con G a → Con G b
  | _, _, _, .lam C, D => C.inst D
  | _, _, _, C, D => .app C D
/-- Contracts all redexes of C at once. -/
def Con.dev : {G : List Kind} → {κ : Kind} → Con G κ → Con G κ
  | _, _, .var X => .var X
  | _, _, .lam C => .lam C.dev
  | _, _, .app C D => if C.isLam then appB C.dev D.dev else .app C.dev D.dev
  | _, _, .fn q A B => .fn q A.dev B.dev
  | _, _, .all κ C => .all κ C.dev
theorem Par.dev {C C' : Con G κ} (p : Par C C') : Par C' C.dev := by
  induction p with
  | var X => exact .var X
  | lam _ ih => exact .lam ih
  | @app G a b C C' D D' p _ ih ih' =>
    cases C with
    | lam C => cases p with | lam p => cases ih with | lam ih => exact .beta ih ih'
    | var _ => exact .app ih ih'
    | app _ _ => exact .app ih ih'
  | fn q _ _ p r => exact .fn q p r
  | all κ _ ih => exact .all κ ih
  | beta _ _ p q => exact p.inst q
inductive Pars : Con G κ → Con G κ → Prop where
  | refl (C : Con G κ) : Pars C C
  | step {C D E : Con G κ} : Par C D → Pars D E → Pars C E
theorem Pars.trans {C D E : Con G κ} (p : Pars C D) (q : Pars D E) : Pars C E := by
  induction p with | refl => exact q | step r _ ih => exact .step r (ih q)
theorem Pars.map {F : Con G κ → Con G' a} (h : ∀ {C D}, Par C D → Par (F C) (F D)) {C D : Con G κ} (p : Pars C D) : Pars (F C) (F D) := by
  induction p with | refl => exact .refl _ | step r _ ih => exact .step (h r) ih
theorem Par.strip {C D E : Con G κ} (p : Par C D) (q : Pars C E) : ∃ F, Pars D F ∧ Par E F := by
  induction q generalizing D with
  | refl => exact ⟨D,.refl _,p⟩
  | step r _ ih => obtain ⟨F,a,b⟩ := ih r.dev; exact ⟨F,.step p.dev a,b⟩
theorem Pars.join {C D E : Con G κ} (p : Pars C D) (q : Pars C E) : ∃ F, Pars D F ∧ Pars E F := by
  induction p generalizing E with
  | refl => exact ⟨E,q,.refl _⟩
  | step r _ ih => obtain ⟨F,a,b⟩ := r.strip q; obtain ⟨F',a',b'⟩ := ih a; exact ⟨F',a',.step b b'⟩
theorem Conv.join {C D : Con G κ} (p : Conv C D) : ∃ E, Pars C E ∧ Pars D E := by
  obtain ⟨n,p⟩ := p
  have two : ∀ {G G' : List Kind} {a b κ : Kind} (F : Con G a → Con G b → Con G' κ) (_ : ∀ {C C' D D'}, Par C C' → Par D D' → Par (F C D) (F C' D'))
      {C C' : Con G a} {D D' : Con G b}, (∃ E, Pars C E ∧ Pars C' E) → (∃ E, Pars D E ∧ Pars D' E) → ∃ E, Pars (F C D) E ∧ Pars (F C' D') E := by
    rintro G G' a b κ F h C C' D D' ⟨E,p,p'⟩ ⟨E',q,q'⟩
    exact ⟨F E E',(p.map fun r => h r (.refl D)).trans (q.map fun r => h (.refl E) r),(p'.map fun r => h r (.refl D')).trans (q'.map fun r => h (.refl E) r)⟩
  induction p with
  | refl C => exact ⟨C,.refl _,.refl _⟩
  | symm _ ih => obtain ⟨E,a,b⟩ := ih; exact ⟨E,b,a⟩
  | trans _ _ p q =>
    obtain ⟨E,a,b⟩ := p; obtain ⟨E',a',b'⟩ := q
    obtain ⟨F,c,d⟩ := b.join a'
    exact ⟨F,a.trans c,b'.trans d⟩
  | mono _ _ ih => exact ih
  | beta C D => exact ⟨C.inst D,.step (.beta (.refl _) (.refl _)) (.refl _),.refl _⟩
  | lam _ ih => obtain ⟨E,a,b⟩ := ih; exact ⟨.lam E,a.map .lam,b.map .lam⟩
  | app _ _ p q =>
    obtain ⟨E,p,p'⟩ := p; obtain ⟨E',q,q'⟩ := q
    exact ⟨.app E E',(p.map (F:=(Con.app · _)) fun r => .app r (.refl _)).trans (q.map (F:=Con.app E) fun r => .app (.refl _) r),
      (p'.map (F:=(Con.app · _)) fun r => .app r (.refl _)).trans (q'.map (F:=Con.app E) fun r => .app (.refl _) r)⟩
  | fn q _ _ p r => exact two (Con.fn q) (Par.fn q) p r
  | all κ _ ih => obtain ⟨E,a,b⟩ := ih; exact ⟨.all κ E,a.map (.all κ),b.map (.all κ)⟩
theorem Par.nf {C D : Con G κ} (p : Par C D) (h : C.nf = true) : D = C := by
  induction p with
  | var X => rfl
  | lam _ ih => rw [ih h]
  | app _ _ p q => simp only [Con.nf,Bool.and_eq_true] at h; rw [p h.1.2,q h.2]
  | fn q _ _ p r => simp only [Con.nf,Bool.and_eq_true] at h; rw [p h.1,r h.2]
  | all κ _ ih => rw [ih h]
  | beta _ _ p q => simp [Con.nf,Con.isLam] at h
theorem Pars.nf {C D : Con G κ} (p : Pars C D) (h : C.nf = true) : D = C := by
  induction p with
  | refl => rfl
  | step r _ ih => have e := r.nf h; subst e; exact ih h
/-- Convertible normal constructors are equal. -/
theorem nf_unique {C D : Con G κ} (p : Conv C D) (hC : C.nf = true) (hD : D.nf = true) : C = D := by
  obtain ⟨E,a,b⟩ := p.join
  rw [← a.nf hC,← b.nf hD]
end FiniteTypes
