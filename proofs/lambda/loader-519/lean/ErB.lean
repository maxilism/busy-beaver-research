-- maxilism | CC BY 4.0
import ErA

/-! Denotations of normal terms are normal; reduction changes a denotation only up to conversion.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
variable {G G' G'' : List Kind} {κ a b : Kind} {e e' : Cl} {t u A : Tm} {σ τ : Sk}

/-! ### Normality -/
theorem Con.nf_sub (C : Con G κ) : ∀ {G' : List Kind} (θ : CSub G G'), (∀ κ X, (θ κ X).nf = true ∧ (θ κ X).isLam = false) → C.nf = true →
    (C.sub θ).nf = true ∧ (C.isLam = false → (C.sub θ).isLam = false) := by
  have l : ∀ {G G' : List Kind} (θ : CSub G G'), (∀ κ X, (θ κ X).nf = true ∧ (θ κ X).isLam = false) → ∀ (a κ : Kind) (X : CV (a::G) κ),
      (θ.lift a κ X).nf = true ∧ (θ.lift a κ X).isLam = false := fun θ h a κ X => by
    cases X with
    | z => exact ⟨rfl,rfl⟩
    | s X => simp only [CSub.lift,Con.wk,Con.nf_ren,Con.isLam_ren]; exact h _ X
  induction C with
  | var X => intro G' θ h _; exact ⟨(h _ X).1,fun _ => (h _ X).2⟩
  | lam C ih => intro G' θ h n; exact ⟨(ih _ (l θ h _) n).1,fun h => by cases h⟩
  | app C D p q =>
    intro G' θ h n
    simp only [Con.nf,Bool.and_eq_true,Bool.not_eq_true'] at n
    have p := p θ h n.1.2; have q := q θ h n.2
    refine ⟨?_,fun _ => rfl⟩
    simp only [Con.sub,Con.nf,p.1,q.1,p.2 n.1.1]; rfl
  | fn t A B p q =>
    intro G' θ h n
    simp only [Con.nf,Bool.and_eq_true] at n
    refine ⟨?_,fun _ => rfl⟩
    simp only [Con.sub,Con.nf,(p θ h n.1).1,(q θ h n.2).1]; rfl
  | all κ C ih => intro G' θ h n; exact ⟨(ih _ (l θ h _) n).1,fun _ => rfl⟩
theorem kob_nf {CA : Con G .st} {K : Con (κ::G) .st} (h : CA.nf = true) (h' : K.nf = true) : (kob CA K).nf = true := by
  simp only [kob,Con.nf,Con.wk,Con.nf_ren,h,h']; rfl
theorem kar_nf {KA : Con (a::G) .st} {K : Con (b::a::G) .st} (h : KA.nf = true) (h' : K.nf = true) : (kar KA K).nf = true := by
  simp only [kar,Con.nf,Con.nf_ren,h,Bool.true_and]
  refine (Con.nf_sub K (appS a b) (fun κ X => ?_) h').1
  cases X with
  | z => exact ⟨rfl,rfl⟩
  | s X => cases X <;> exact ⟨rfl,rfl⟩
def Out.nf : Out G → Bool
  | .con _ C => C.nf
  | .knd _ K => K.nf
def Tm.isLam : Tm → Bool
  | .lam _ _ => true
  | _ => false
def Out.ne : Out G → Bool
  | .con _ C => !C.isLam
  | .knd _ _ => true
theorem Er.nf {o : Out (gk e)} (p : Er e t o) (h : Normal t) : o.nf = true ∧ (t.isLam = false → o.ne = true) := by
  have hf : ∀ {f u : Tm}, Normal (.app f u) → Normal f ∧ Normal u ∧ f.isLam = false := fun {f u} h => by
    refine ⟨fun _ r => h _ (.app1 _ r),fun _ r => h _ (.app2 _ r),?_⟩
    cases f with | lam A t => exact absurd (.beta A t u) (h _) | _ => rfl
  induction p with
  | star => exact ⟨rfl,fun _ => rfl⟩
  | var _ => exact ⟨rfl,fun _ => rfl⟩
  | app1 _ ih => obtain ⟨a,b,c⟩ := hf h; exact ⟨(ih a).1,fun _ => (ih a).2 c⟩
  | app2 _ _ p q =>
    obtain ⟨a,b,c⟩ := hf h
    have p1 := p a; have p2 := p1.2 c; have q1 := q b
    simp only [Out.nf,Out.ne] at *
    exact ⟨by simp only [Con.nf,p1.1,p2,q1.1]; rfl,fun _ => rfl⟩
  | lam1 _ _ _ q => exact ⟨(q fun _ r => h _ (.lam2 _ r)).1,fun h => by cases h⟩
  | lam2 _ _ _ q => exact ⟨(q fun _ r => h _ (.lam2 _ r)).1,fun h => by cases h⟩
  | pi11 _ _ p q =>
    have p := (p fun _ r => h _ (.pi1 _ r)).1; have q := (q fun _ r => h _ (.pi2 _ r)).1
    exact ⟨by simp only [Out.nf,Con.nf] at *; rw [p,q]; rfl,fun _ => rfl⟩
  | pi12 _ _ p q => exact ⟨kob_nf (p fun _ r => h _ (.pi1 _ r)).1 (q fun _ r => h _ (.pi2 _ r)).1,fun _ => rfl⟩
  | pi21 _ _ p q =>
    have p := (p fun _ r => h _ (.pi1 _ r)).1; have q := (q fun _ r => h _ (.pi2 _ r)).1
    exact ⟨by simp only [Out.nf,Con.nf] at *; rw [p,q]; rfl,fun _ => rfl⟩
  | pi22 _ _ p q => exact ⟨kar_nf (p fun _ r => h _ (.pi1 _ r)).1 (q fun _ r => h _ (.pi2 _ r)).1,fun _ => rfl⟩

/-! ### Reduction -/
inductive OConv : Out G → Out G → Prop where
  | con {σ : Sk} {C C' : Con G σ.er} : Conv C C' → OConv (.con σ C) (.con σ C')
  | knd {σ : Sk} {K K' : Con (σ.er::G) .st} : Conv K K' → OConv (.knd σ K) (.knd σ K')
theorem OConv.refl (o : Out G) : OConv o o := by cases o; exact .con (.refl _); exact .knd (.refl _)
theorem OConv.trans {o o' o'' : Out G} (p : OConv o o') (q : OConv o' o'') : OConv o o'' := by
  cases p with
  | con p => cases q with | con q => exact .con (p.trans q)
  | knd p => cases q with | knd q => exact .knd (p.trans q)
theorem kob_conv {CA CA' : Con G .st} {K K' : Con (κ::G) .st} (p : Conv CA CA') (q : Conv K K') : Conv (kob CA K) (kob CA' K') := (p.ren _).fn q
theorem kar_conv {KA KA' : Con (a::G) .st} {K K' : Con (b::a::G) .st} (p : Conv KA KA') (q : Conv K K') : Conv (kar KA K) (kar KA' K') :=
  ((p.ren _).fn (q.sub _)).all
theorem Er.red {o : Out (gk e)} (p : Er e t o) : ∀ {t' : Tm}, Red t t' → ∃ o', Er e t' o' ∧ OConv o o' := by
  induction p with
  | star => intro _ r; cases r
  | var _ => intro _ r; cases r
  | @app1 e t u σ C p ih =>
    intro t' r
    cases r with
    | beta A b _ => cases p with | lam1 pA pb => exact ⟨_,pb.inst1 u,.refl _⟩
    | app1 _ r => obtain ⟨o',q,c⟩ := ih r; cases c with | con c => exact ⟨_,.app1 q,.con c⟩
    | app2 _ r => exact ⟨_,.app1 p,.refl _⟩
  | @app2 e t u σ τ C D p q ih ih' =>
    intro t' r
    cases r with
    | beta A b _ => cases p with | lam2 pA pb => exact ⟨_,pb.inst2 q,.con (.beta _ _)⟩
    | app1 _ r => obtain ⟨o',p',c⟩ := ih r; cases c with | con c => exact ⟨_,.app2 p' q,.con (c.app (.refl _))⟩
    | app2 _ r => obtain ⟨o',q',c⟩ := ih' r; cases c with | con c => exact ⟨_,.app2 p q',.con (.app (.refl _) c)⟩
  | lam1 p q ih ih' =>
    intro t' r
    cases r with
    | lam1 _ r => obtain ⟨o',p',c⟩ := ih r; cases c with | con c => exact ⟨_,.lam1 p' q,.refl _⟩
    | lam2 _ r => obtain ⟨o',q',c⟩ := ih' r; cases c with | con c => exact ⟨_,.lam1 p q',.con c⟩
  | lam2 p q ih ih' =>
    intro t' r
    cases r with
    | lam1 _ r => obtain ⟨o',p',c⟩ := ih r; cases c with | knd c => exact ⟨_,.lam2 p' q,.refl _⟩
    | lam2 _ r => obtain ⟨o',q',c⟩ := ih' r; cases c with | con c => exact ⟨_,.lam2 p q',.con c.lam⟩
  | pi11 p q ih ih' =>
    intro t' r
    cases r with
    | pi1 _ r => obtain ⟨o',p',c⟩ := ih r; cases c with | con c => exact ⟨_,.pi11 p' q,.con (c.fn (.refl _))⟩
    | pi2 _ r => obtain ⟨o',q',c⟩ := ih' r; cases c with | con c => exact ⟨_,.pi11 p q',.con (.fn (.refl _) c)⟩
  | pi12 p q ih ih' =>
    intro t' r
    cases r with
    | pi1 _ r => obtain ⟨o',p',c⟩ := ih r; cases c with | con c => exact ⟨_,.pi12 p' q,.knd (kob_conv c (.refl _))⟩
    | pi2 _ r => obtain ⟨o',q',c⟩ := ih' r; cases c with | knd c => exact ⟨_,.pi12 p q',.knd (kob_conv (.refl _) c)⟩
  | pi21 p q ih ih' =>
    intro t' r
    cases r with
    | pi1 _ r => obtain ⟨o',p',c⟩ := ih r; cases c with | knd c => exact ⟨_,.pi21 p' q,.con (c.fn (.refl _)).all⟩
    | pi2 _ r => obtain ⟨o',q',c⟩ := ih' r; cases c with | con c => exact ⟨_,.pi21 p q',.con (Conv.fn (.refl _) c).all⟩
  | pi22 p q ih ih' =>
    intro t' r
    cases r with
    | pi1 _ r => obtain ⟨o',p',c⟩ := ih r; cases c with | knd c => exact ⟨_,.pi22 p' q,.knd (kar_conv c (.refl _))⟩
    | pi2 _ r => obtain ⟨o',q',c⟩ := ih' r; cases c with | knd c => exact ⟨_,.pi22 p q',.knd (kar_conv (.refl _) c)⟩
theorem Er.reds {o : Out (gk e)} (p : Er e t o) {t' : Tm} (r : Reds t t') : ∃ o', Er e t' o' ∧ OConv o o' := by
  induction r generalizing o with
  | refl => exact ⟨o,p,.refl _⟩
  | step r _ ih => obtain ⟨o1,p1,c1⟩ := p.red r; obtain ⟨o2,p2,c2⟩ := ih p1; exact ⟨o2,p2,c1.trans c2⟩
theorem Er.con_nf {C : Con (gk e) σ.er} (p : Er e t (.con σ C)) {t' : Tm} (r : NF t t') : ∃ C', Er e t' (.con σ C') ∧ C'.nf = true ∧ Conv C C' := by
  obtain ⟨o,q,c⟩ := p.reds r.1
  cases c with | con c => exact ⟨_,q,(q.nf r.2).1,c⟩
theorem Er.knd_nf {K : Con (σ.er::gk e) .st} (p : Er e t (.knd σ K)) {t' : Tm} (r : NF t t') : ∃ K', Er e t' (.knd σ K') ∧ K'.nf = true ∧ Conv K K' := by
  obtain ⟨o,q,c⟩ := p.reds r.1
  cases c with | knd c => exact ⟨_,q,(q.nf r.2).1,c⟩

/-! ### Conversions between products -/
theorem Pars.fn_inv {q : Bool} {A B N : Con G .st} (p : Pars (.fn q A B) N) : ∃ A' B', N = .fn q A' B' ∧ Pars A A' ∧ Pars B B' := by
  generalize h : Con.fn q A B = C at p
  induction p generalizing A B with
  | refl => exact ⟨A,B,h.symm,.refl _,.refl _⟩
  | step r _ ih =>
    subst h; cases r with
    | fn _ r r' => obtain ⟨A',B',e,p,p'⟩ := ih rfl; exact ⟨A',B',e,.step r p,.step r' p'⟩
theorem Pars.all_inv {A : Con (κ::G) .st} {N : Con G .st} (p : Pars (.all κ A) N) : ∃ A', N = .all κ A' ∧ Pars A A' := by
  generalize h : Con.all κ A = C at p
  induction p generalizing A with
  | refl => exact ⟨A,h.symm,.refl _⟩
  | step r _ ih =>
    subst h; cases r with
    | all _ r => obtain ⟨A',e,p⟩ := ih rfl; exact ⟨A',e,.step r p⟩
theorem Par.conv {C D : Con G κ} (p : Par C D) : Conv C D := by
  induction p with
  | var X => exact .refl _
  | lam _ ih => exact ih.lam
  | app _ _ p q => exact p.app q
  | fn q _ _ p r => exact p.fn r
  | all κ _ ih => exact ih.all
  | beta _ _ p q => exact (p.lam.app q).trans (.beta _ _)
theorem Pars.conv {C D : Con G κ} (p : Pars C D) : Conv C D := by
  induction p with | refl => exact .refl _ | step r _ ih => exact r.conv.trans ih
theorem Conv.fn_inv {q : Bool} {A B N : Con G .st} (p : Conv (.fn q A B) N) (h : N.nf = true) : ∃ A' B', N = .fn q A' B' ∧ Conv A A' ∧ Conv B B' := by
  obtain ⟨E,r,r'⟩ := p.join
  rw [r'.nf h] at r
  obtain ⟨A',B',e,a,b⟩ := r.fn_inv; exact ⟨A',B',e,a.conv,b.conv⟩
theorem Conv.all_inv {A : Con (κ::G) .st} {N : Con G .st} (p : Conv (.all κ A) N) (h : N.nf = true) : ∃ A', N = .all κ A' ∧ Conv A A' := by
  obtain ⟨E,r,r'⟩ := p.join
  rw [r'.nf h] at r
  obtain ⟨A',e,a⟩ := r.all_inv; exact ⟨A',e,a.conv⟩
end FiniteTypes
