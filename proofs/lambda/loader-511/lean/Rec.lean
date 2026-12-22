-- maxilism | CC BY 4.0
import JRule

/-! The invariant of Loader's judgements and its preservation by the six rules.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Loader
variable {G G' G'' : List Kind} {κ a b : Kind} {e e' : Cl} {t u A T : Tm} {σ τ : Sk}

/-! ### Context -/
/-- Classes e and J-types E of the context Γ. Every entry has a raw version with a derivation in J. -/
inductive CtxOk (s W : Nat) : List Tm → (e : Cl) → List (Con (gk e) .st) → Prop where
  | nil : CtxOk s W [] [] []
  | ob {Γ : List Tm} {e : Cl} {E : List (Con (gk e) .st)} {A a : Tm} {CA : Con (gk e) .st} : CtxOk s W Γ e E → Normal A → Er e A (.con .st CA) → CA.kw ≤ W →
      Reds a A → a.size ≤ s → J s s (gk e) E a CA.el → CtxOk s W (A::Γ) (none::e) (CA::E)
  | cn {Γ : List Tm} {e : Cl} {E : List (Con (gk e) .st)} {A a : Tm} {σ : Sk} {KA : Con (σ.er::gk e) .st} : CtxOk s W Γ e E → Normal A → Er e A (.knd σ KA) → KA.kw ≤ W → σ.er.w ≤ W →
      Reds a A → a.size ≤ s → J s s (gk e) E a (.all σ.er KA.el) → CtxOk s W (A::Γ) (some σ::e) (KA::E.map (Con.wk σ.er))
theorem CtxOk.ctx {s W : Nat} {Γ : List Tm} {E : List (Con (gk e) .st)} (p : CtxOk s W Γ e E) : ctx Γ = some ⟨e,E⟩ := by
  induction p with
  | nil => rfl
  | ob _ _ h _ _ _ _ ih => simp only [FiniteTypes.ctx,ih,h.er]
  | cn _ _ h _ _ _ _ _ ih => simp only [FiniteTypes.ctx,ih,h.er]
theorem CtxOk.mono {s W s' W' : Nat} {Γ : List Tm} {E : List (Con (gk e) .st)} (p : CtxOk s W Γ e E) (l : s ≤ s') (l' : W ≤ W') : CtxOk s' W' Γ e E := by
  induction p with
  | nil => exact .nil
  | ob _ n h k r z j ih => exact .ob ih n h (Nat.le_trans k l') r (Nat.le_trans z l) (j.up l l)
  | cn _ n h k k' r z j ih => exact .cn ih n h (Nat.le_trans k l') (Nat.le_trans k' l') r (Nat.le_trans z l) (j.up l l)

/-- The invariant. r and q are raw versions of t and T, C is the J-type of t, in normal form. -/
inductive Inv (s W : Nat) (Γ : List Tm) (t T : Tm) : Prop where
  | mk {e : Cl} {E : List (Con (gk e) .st)} {C : Con (gk e) .st} {r q : Tm} : CtxOk s W Γ e E → Normal t → Normal T → Ty e t T C → C.nf = true → C.kw ≤ W →
      (∀ σ K D, Er e T (.knd σ K) → Er e t (.con σ D) → D.m ≤ s ∧ D.kw ≤ W) →
      J s s (gk e) E r C → J s s (gk e) E q C.el → Reds r t → Reds q T → r.size ≤ s → q.size ≤ s → Inv s W Γ t T
theorem Inv.mono {s W s' W' : Nat} {Γ : List Tm} (p : Inv s W Γ t T) (l : s ≤ s') (l' : W ≤ W') : Inv s' W' Γ t T := by
  cases p with
  | mk c n n' ty nf kw im j j' r r' z z' =>
    exact .mk (c.mono l l') n n' ty nf (Nat.le_trans kw l') (fun σ K D h h' => ⟨Nat.le_trans (im σ K D h h').1 l,Nat.le_trans (im σ K D h h').2 l'⟩)
      (j.up l l) (j'.up l l) r r' (Nat.le_trans z l) (Nat.le_trans z' l)

/-! ### Terms whose type is a sort -/
theorem Ty.star {C : Con (gk e) .st} (p : Ty e A .star C) (h : Normal A) (n : C.nf = true) : ∃ CA : Con (gk e) Sk.st.er, Er e A (.con .st CA) ∧ C = Con.el CA := by
  cases p with
  | obj h => cases h
  | con h1 h2 c =>
    cases h1
    have hn := (h2.nf h).1
    exact ⟨_,h2,(nf_unique c (by simp only [Con.inst,Con.sub,CSub.one,Con.nf]; simp only [Out.nf] at hn; rw [hn]; rfl) n).symm⟩
  | ex h => cases h.ex
theorem Ty.box {C : Con (gk e) .st} (p : Ty e A .box C) (h : Normal A) (n : C.nf = true) : ∃ (σ : Sk) (K : Con (σ.er::gk e) .st), Er e A (.knd σ K) ∧ C = .all σ.er K.el := by
  cases p with
  | obj h => cases h
  | con h => cases h
  | ex h => cases h with
    | base h1 c =>
      have hn := (h1.nf h).1
      exact ⟨_,_,h1,(nf_unique c (by simp only [Con.nf]; simp only [Out.nf] at hn; rw [hn]; rfl) n).symm⟩
/-- What a judgement A : s says when A becomes a context entry. -/
theorem Inv.entry {s W : Nat} {Γ : List Tm} {S : Tm} (p : Inv s W Γ A S) (h : sort S = true) :
    ∃ (e : Cl) (E : List (Con (gk e) .st)), CtxOk s W Γ e E ∧ Normal A ∧ ∃ a, Reds a A ∧ a.size ≤ s ∧
      ((∃ CA : Con (gk e) Sk.st.er, CtxOk s W (A::Γ) (none::e) (CA::E) ∧ Er e A (.con .st CA) ∧ CA.kw ≤ W ∧ J s s (gk e) E a CA.el) ∨
      ∃ (σ : Sk) (KA : Con (σ.er::gk e) .st), CtxOk s W (A::Γ) (some σ::e) (KA::E.map (Con.wk σ.er)) ∧ Er e A (.knd σ KA) ∧ KA.kw ≤ W ∧ σ.er.w ≤ W ∧ J s s (gk e) E a (.all σ.er KA.el)) := by
  cases p with
  | @mk e E C r q c n n' ty nf kw im j j' rt rT z z' =>
    refine ⟨e,E,c,n,r,rt,z,?_⟩
    have hs : S = .star ∨ S = .box := by simpa [sort] using h
    rcases hs with rfl|rfl
    · obtain ⟨CA,hA,rfl⟩ := ty.star n nf
      simp only [Con.kw] at kw
      exact .inl ⟨CA,.ob c n hA (by omega) rt z j,hA,by omega,j⟩
    · obtain ⟨σ,K,hA,rfl⟩ := ty.box n nf
      simp only [Con.kw] at kw
      exact .inr ⟨σ,K,.cn c n hA (by omega) (by omega) rt z j,hA,by omega,by omega,j⟩

/-! ### Normal terms -/
theorem Normal.up (h : Normal t) : Normal t.up := by
  have back : ∀ {t : Tm} {ρ : Nat → Nat} {u : Tm}, Red (t.ren ρ) u → ∃ v, Red t v := by
    intro t
    induction t with
    | star | box | var => intro ρ u r; cases r
    | app f a p q =>
      intro ρ u r
      cases f with
      | lam A b => exact ⟨_,.beta A b a⟩
      | _ => cases r with
        | app1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.app1 _ h⟩
        | app2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.app2 _ h⟩
    | cod f a p q =>
      intro ρ u r
      cases f with
      | pi A b => exact ⟨_,.cod A b a⟩
      | _ => cases r with
        | cod1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.cod1 _ h⟩
        | cod2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.cod2 _ h⟩
    | lam f a p q =>
      intro ρ u r
      cases r with
      | lam1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.lam1 _ h⟩
      | lam2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.lam2 _ h⟩
    | pi f a p q =>
      intro ρ u r
      cases r with
      | pi1 _ r => obtain ⟨v,h⟩ := p r; exact ⟨_,.pi1 _ h⟩
      | pi2 _ r => obtain ⟨v,h⟩ := q r; exact ⟨_,.pi2 _ h⟩
  intro u r; obtain ⟨v,h'⟩ := back r; exact h v h'
theorem Normal.lam (h : Normal A) (h' : Normal t) : Normal (.lam A t) := fun u r => by
  cases r with | lam1 _ r => exact h _ r | lam2 _ r => exact h' _ r
theorem Normal.pi (h : Normal A) (h' : Normal t) : Normal (.pi A t) := fun u r => by
  cases r with | pi1 _ r => exact h _ r | pi2 _ r => exact h' _ r
theorem size_up2 (t : Tm) : t.up.size ≤ 2*t.size := by
  have := t.size_ren_add Nat.succ (fun i => Nat.le_refl _); have := t.lv_le
  show (t.ren Nat.succ).size ≤ _; omega

/-! ### Measures of substituted constructors -/
theorem Con.m_sub {w' : Nat} (hw : 1 ≤ w') (C : Con G κ) : ∀ {G' : List Kind} (θ : CSub G G'), (∀ κ X, (θ κ X).m ≤ 100*κ.w*w') → (C.sub θ).m ≤ C.m*w' := by
  have l : ∀ {G G' : List Kind} (θ : CSub G G'), (∀ κ X, (θ κ X).m ≤ 100*κ.w*w') → ∀ (a κ : Kind) (X : CV (a::G) κ), (θ.lift a κ X).m ≤ 100*κ.w*w' := fun θ h a κ X => by
    cases X with
    | z => exact Nat.le_mul_of_pos_right _ hw
    | s X => simp only [CSub.lift,Con.wk,Con.m_ren]; exact h _ X
  induction C with
  | var X => intro G' θ h; exact h _ X
  | @lam G a b C ih =>
    intro G' θ h; have := ih _ (l θ h a); have := Nat.le_mul_of_pos_right (100*a.w) hw
    simp only [Con.sub,Con.m,Nat.add_mul]; omega
  | app C D p q => intro G' θ h; have := p θ h; have := q θ h; simp only [Con.sub,Con.m,Nat.add_mul]; omega
  | fn t A B p q => intro G' θ h; have := p θ h; have := q θ h; simp only [Con.sub,Con.m,Nat.add_mul]; omega
  | all κ C ih =>
    intro G' θ h; have := ih _ (l θ h κ); have := Nat.le_mul_of_pos_right (100*κ.w) hw
    simp only [Con.sub,Con.m,Nat.add_mul]; omega
theorem Con.kw_sub {w' : Nat} (C : Con G κ) : ∀ {G' : List Kind} (θ : CSub G G'), C.kw ≤ w' → (∀ κ X, κ.w ≤ w' → (θ κ X).kw ≤ w') → (C.sub θ).kw ≤ w' := by
  have l : ∀ {G G' : List Kind} (θ : CSub G G'), (∀ κ X, κ.w ≤ w' → (θ κ X).kw ≤ w') → ∀ (a κ : Kind) (X : CV (a::G) κ), κ.w ≤ w' → (θ.lift a κ X).kw ≤ w' := fun θ h a κ X k => by
    cases X with
    | z => exact k
    | s X => simp only [CSub.lift,Con.wk,Con.kw_ren]; exact h _ X k
  induction C with
  | var X => intro G' θ k h; exact h _ X k
  | lam C ih => intro G' θ k h; simp only [Con.kw,Con.sub] at *; have := ih _ (by omega) (l θ h _); omega
  | app C D p q => intro G' θ k h; simp only [Con.kw,Con.sub] at *; have := p θ (by omega) h; have := q θ (by omega) h; omega
  | fn t A B p q => intro G' θ k h; simp only [Con.kw,Con.sub] at *; have := p θ (by omega) h; have := q θ (by omega) h; omega
  | all κ C ih => intro G' θ k h; simp only [Con.kw,Con.sub] at *; have := ih _ (by omega) (l θ h _); omega
theorem kar_m {W s : Nat} {KA : Con (a::G) .st} {K : Con (b::a::G) .st} (h1 : KA.m ≤ s) (h2 : K.m ≤ s) (w1 : a.w ≤ W) (w2 : b.w ≤ W) (h : 100*W ≤ s) :
    (kar KA K).m ≤ s*s + 2*s + 200 := by
  have wb := b.w_pos; have wa := a.w_pos
  have k := Con.m_sub (w':=4*W) (by omega) K (appS a b) (fun κ X => by
    cases X with
    | z =>
      rw [CSub.ext (θ:=appS a b) (θ':=appS a b) fun _ _ => rfl]
      show 100*(a.w+b.w)+100*a.w+100 ≤ 100*b.w*(4*W)
      have := Nat.mul_le_mul_right (4*W) (show 100 ≤ 100*b.w by omega); omega
    | s X => cases X with
      | z => exact Nat.le_mul_of_pos_right _ (by omega)
      | s X => exact Nat.le_mul_of_pos_right _ (by omega))
  have := Nat.mul_le_mul h2 (show 4*W ≤ s by omega)
  simp only [kar,Con.m,Con.m_ren]; omega
theorem kar_kw {W : Nat} {KA : Con (a::G) .st} {K : Con (b::a::G) .st} (h1 : KA.kw ≤ W) (h2 : K.kw ≤ W) (w1 : a.w ≤ W) (w2 : b.w ≤ W) : (kar KA K).kw ≤ 2*W := by
  have k := Con.kw_sub (w':=2*W) K (appS a b) (by omega) (fun κ X k => by
    cases X with
    | z => show max (a.w+b.w) a.w ≤ _; omega
    | s X => cases X <;> exact k)
  simp only [kar,Con.kw,Con.kw_ren]; omega
end FiniteTypes
