-- maxilism | CC BY 4.0
import Erase
import ConB

/-! The denotation of raw terms as a relation: determinism, renaming, substitution.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
variable {G G' G'' : List Kind} {κ a b : Kind} {e e' : Cl} {t u A : Tm} {σ τ : Sk}

/-- The graph of `er`. -/
inductive Er : (e : Cl) → Tm → Out (gk e) → Prop where
  | star {e : Cl} : Er e .star (.knd .st (.el (.var .z)))
  | var {e : Cl} {i : Nat} {σ : Sk} {X : CV (gk e) σ.er} : look e i = some ⟨σ,X⟩ → Er e (.var i) (.con σ (.var X))
  | app1 {e : Cl} {t u : Tm} {σ : Sk} {C : Con (gk e) (Sk.ob σ).er} : Er e t (.con (.ob σ) C) → Er e (.app t u) (.con σ C)
  | app2 {e : Cl} {t u : Tm} {σ τ : Sk} {C : Con (gk e) (Sk.ar σ τ).er} {D : Con (gk e) σ.er} :
      Er e t (.con (.ar σ τ) C) → Er e u (.con σ D) → Er e (.app t u) (.con τ (.app C D))
  | lam1 {e : Cl} {A t : Tm} {σ : Sk} {CA : Con (gk e) Sk.st.er} {C : Con (gk e) σ.er} :
      Er e A (.con .st CA) → Er (none::e) t (.con σ C) → Er e (.lam A t) (.con (.ob σ) C)
  | lam2 {e : Cl} {A t : Tm} {σ τ : Sk} {KA : Con (σ.er::gk e) .st} {C : Con (σ.er::gk e) τ.er} :
      Er e A (.knd σ KA) → Er (some σ::e) t (.con τ C) → Er e (.lam A t) (.con (.ar σ τ) (.lam C))
  | pi11 {e : Cl} {A t : Tm} {CA CB : Con (gk e) Sk.st.er} :
      Er e A (.con .st CA) → Er (none::e) t (.con .st CB) → Er e (.pi A t) (.con .st (.fn false CA CB))
  | pi12 {e : Cl} {A t : Tm} {τ : Sk} {CA : Con (gk e) Sk.st.er} {K : Con (τ.er::gk e) .st} :
      Er e A (.con .st CA) → Er (none::e) t (.knd τ K) → Er e (.pi A t) (.knd (.ob τ) (kob CA K))
  | pi21 {e : Cl} {A t : Tm} {σ : Sk} {KA : Con (σ.er::gk e) .st} {CB : Con (σ.er::gk e) Sk.st.er} :
      Er e A (.knd σ KA) → Er (some σ::e) t (.con .st CB) → Er e (.pi A t) (.con .st (.all σ.er (.fn false KA CB)))
  | pi22 {e : Cl} {A t : Tm} {σ τ : Sk} {KA : Con (σ.er::gk e) .st} {K : Con (τ.er::σ.er::gk e) .st} :
      Er e A (.knd σ KA) → Er (some σ::e) t (.knd τ K) → Er e (.pi A t) (.knd (.ar σ τ) (kar KA K))

theorem Er.er {o : Out (gk e)} (p : Er e t o) : er e t = some o := by
  induction p with
  | star => rfl
  | var h => simp only [FiniteTypes.er,h]; rfl
  | app1 _ ih => simp only [FiniteTypes.er,ih]
  | app2 _ _ p q => simp only [FiniteTypes.er,p,q,dite_true]
  | lam1 _ _ p q => simp only [FiniteTypes.er,p,q]
  | lam2 _ _ p q => simp only [FiniteTypes.er,p,q]
  | pi11 _ _ p q => simp only [FiniteTypes.er,p,q]
  | pi12 _ _ p q => simp only [FiniteTypes.er,p,q]
  | pi21 _ _ p q => simp only [FiniteTypes.er,p,q]
  | pi22 _ _ p q => simp only [FiniteTypes.er,p,q]
/-- A raw term denotes at most one thing. -/
theorem Er.det {o o' : Out (gk e)} (p : Er e t o) (q : Er e t o') : o = o' := Option.some.inj (p.er.symm.trans q.er)

/-! ### Renaming and substitution of denotations -/
def Out.ren (θ : CRen G G') : Out G → Out G'
  | .con σ C => .con σ (C.ren θ)
  | .knd σ K => .knd σ (K.ren (θ.lift _))
def Out.sub (θ : CSub G G') : Out G → Out G'
  | .con σ C => .con σ (C.sub θ)
  | .knd σ K => .knd σ (K.sub (θ.lift _))
theorem kob_sub (CA : Con G .st) (K : Con (κ::G) .st) (θ : CSub G G') : (kob CA K).sub (θ.lift κ) = kob (CA.sub θ) (K.sub (θ.lift κ)) := by
  simp only [kob,Con.sub,Con.wk,Con.ren_sub,Con.sub_ren]; rfl
theorem kar_sub (KA : Con (a::G) .st) (K : Con (b::a::G) .st) (θ : CSub G G') :
    (kar KA K).sub (θ.lift (.ar a b)) = kar (KA.sub (θ.lift a)) (K.sub ((θ.lift a).lift b)) := by
  simp only [kar,Con.sub,Con.ren_sub,Con.sub_ren,Con.sub_sub]
  congr 1; congr 1
  · congr 1; exact CSub.ext fun κ X => by
      cases X with
      | z => rfl
      | s X => simp only [underR,CSub.lift,Con.wk,Con.ren_ren]
  · congr 1; exact CSub.ext fun κ X => by
      cases X with
      | z => rfl
      | s X => cases X with
        | z => rfl
        | s X => simp only [appS,CSub.lift,Con.wk,Con.sub,Con.ren_ren,Con.ren_sub]; rw [Con.ren_eq]
theorem Out.ren_sub (θ : CRen G G') (o : Out G) : o.ren θ = o.sub fun _ X => .var (θ _ X) := by
  cases o with
  | con σ C => simp only [Out.ren,Out.sub,Con.ren_eq]
  | knd σ K =>
    simp only [Out.ren,Out.sub,Con.ren_eq]
    congr 2; exact CSub.ext fun κ X => by cases X <;> rfl
theorem CRen.lift_eq (θ : CRen G G') (a : Kind) : (fun κ X => .var (θ.lift a κ X) : CSub (a::G) (a::G')) = CSub.lift a fun _ X => .var (θ _ X) :=
  CSub.ext fun κ X => by cases X <;> rfl
theorem kob_ren (CA : Con G .st) (K : Con (κ::G) .st) (θ : CRen G G') : (kob CA K).ren (θ.lift κ) = kob (CA.ren θ) (K.ren (θ.lift κ)) := by
  simp only [Con.ren_eq,CRen.lift_eq,kob_sub]
theorem kar_ren (KA : Con (a::G) .st) (K : Con (b::a::G) .st) (θ : CRen G G') :
    (kar KA K).ren (θ.lift (.ar a b)) = kar (KA.ren (θ.lift a)) (K.ren ((θ.lift a).lift b)) := by
  simp only [Con.ren_eq,CRen.lift_eq,kar_sub]
theorem Out.sub_var (o : Out G) : o.sub (fun _ X => .var X) = o := by
  cases o with
  | con σ C => simp only [Out.sub,Con.sub_var]
  | knd σ K => simp only [Out.sub,CSub.lift_var,Con.sub_var]

theorem Er.ren {o : Out (gk e)} (p : Er e t o) : ∀ {e' : Cl} {ρ : Nat → Nat} (θ : CRen (gk e) (gk e')),
    (∀ i σ X, look e i = some ⟨σ,X⟩ → look e' (ρ i) = some ⟨σ,θ _ X⟩) → Er e' (t.ren ρ) (o.ren θ) := by
  have l1 : ∀ {e e' : Cl} {ρ : Nat → Nat} (θ : CRen (gk e) (gk e')), (∀ i σ X, look e i = some ⟨σ,X⟩ → look e' (ρ i) = some ⟨σ,θ _ X⟩) →
      ∀ i σ X, look (none::e) i = some ⟨σ,X⟩ → look (none::e') (Tm.upr ρ i) = some ⟨σ,θ _ X⟩ := fun θ h i σ X p => by
    cases i with | zero => cases p | succ i => exact h i σ X p
  have l2 : ∀ {e e' : Cl} {ρ : Nat → Nat} (θ : CRen (gk e) (gk e')), (∀ i σ X, look e i = some ⟨σ,X⟩ → look e' (ρ i) = some ⟨σ,θ _ X⟩) →
      ∀ (τ : Sk) i σ X, look (some τ::e) i = some ⟨σ,X⟩ → look (some τ::e') (Tm.upr ρ i) = some ⟨σ,CRen.lift τ.er θ _ X⟩ := fun θ h τ i σ X p => by
    cases i with
    | zero => cases p; rfl
    | succ i =>
      obtain ⟨⟨σ',X'⟩,h1,h2⟩ := Option.map_eq_some_iff.mp p
      cases h2
      simp only [Tm.upr,look,h i _ _ h1]; rfl
  induction p with
  | star => intro e' ρ θ h; exact .star
  | var p => intro e' ρ θ h; exact .var (h _ _ _ p)
  | app1 _ ih => intro e' ρ θ h; exact .app1 (ih θ h)
  | app2 _ _ p q => intro e' ρ θ h; exact .app2 (p θ h) (q θ h)
  | lam1 _ _ p q => intro e' ρ θ h; exact .lam1 (p θ h) (q (e':=none::e') θ (l1 θ h))
  | lam2 _ _ p q => intro e' ρ θ h; exact .lam2 (p θ h) (q (e':=some _::e') (θ.lift _) (l2 θ h _))
  | pi11 _ _ p q => intro e' ρ θ h; exact .pi11 (p θ h) (q (e':=none::e') θ (l1 θ h))
  | pi12 _ _ p q =>
    intro e' ρ θ h
    exact cast (congrArg (fun K => Er e' _ (.knd (.ob _) K)) (kob_ren _ _ θ).symm) (Er.pi12 (p θ h) (q (e':=none::e') θ (l1 θ h)))
  | pi21 _ _ p q => intro e' ρ θ h; exact .pi21 (p θ h) (q (e':=some _::e') (θ.lift _) (l2 θ h _))
  | pi22 _ _ p q =>
    intro e' ρ θ h
    exact cast (congrArg (fun K => Er e' _ (.knd (.ar _ _) K)) (kar_ren _ _ θ).symm) (Er.pi22 (p θ h) (q (e':=some _::e') (θ.lift _) (l2 θ h _)))
theorem Er.sub {o : Out (gk e)} (p : Er e t o) : ∀ {e' : Cl} {s : Nat → Tm} (θ : CSub (gk e) (gk e')),
    (∀ i σ X, look e i = some ⟨σ,X⟩ → Er e' (s i) (.con σ (θ _ X))) → Er e' (t.sub s) (o.sub θ) := by
  have l1 : ∀ {e e' : Cl} {s : Nat → Tm} (θ : CSub (gk e) (gk e')), (∀ i σ X, look e i = some ⟨σ,X⟩ → Er e' (s i) (.con σ (θ _ X))) →
      ∀ i σ X, look (none::e) i = some ⟨σ,X⟩ → Er (none::e') (Tm.ups s i) (.con σ (θ _ X)) := fun {e e' s} θ h i σ X p => by
    cases i with
    | zero => cases p
    | succ i =>
      have r := (h i σ X p).ren (e':=none::e') (ρ:=Nat.succ) (fun _ X => X) (fun i σ X h => h)
      simp only [Out.ren,Con.ren_id] at r; exact r
  have l2 : ∀ {e e' : Cl} {s : Nat → Tm} (θ : CSub (gk e) (gk e')), (∀ i σ X, look e i = some ⟨σ,X⟩ → Er e' (s i) (.con σ (θ _ X))) →
      ∀ (τ : Sk) i σ X, look (some τ::e) i = some ⟨σ,X⟩ → Er (some τ::e') (Tm.ups s i) (.con σ (CSub.lift τ.er θ _ X)) := fun {e e' s} θ h τ i σ X p => by
    cases i with
    | zero => cases p; exact .var rfl
    | succ i =>
      obtain ⟨⟨σ',X'⟩,h1,h2⟩ := Option.map_eq_some_iff.mp p
      cases h2
      exact (h i _ _ h1).ren (e':=some τ::e') (ρ:=Nat.succ) (fun _ X => .s X) (fun i σ X h => by simp only [look,h]; rfl)
  induction p with
  | star => intro e' s θ h; exact .star
  | var p => intro e' s θ h; exact h _ _ _ p
  | app1 _ ih => intro e' s θ h; exact .app1 (ih θ h)
  | app2 _ _ p q => intro e' s θ h; exact .app2 (p θ h) (q θ h)
  | lam1 _ _ p q => intro e' s θ h; exact .lam1 (p θ h) (q (e':=none::e') θ (l1 θ h))
  | lam2 _ _ p q => intro e' s θ h; exact .lam2 (p θ h) (q (e':=some _::e') (θ.lift _) (l2 θ h _))
  | pi11 _ _ p q => intro e' s θ h; exact .pi11 (p θ h) (q (e':=none::e') θ (l1 θ h))
  | pi12 _ _ p q =>
    intro e' s θ h
    exact cast (congrArg (fun K => Er e' _ (.knd (.ob _) K)) (kob_sub _ _ θ).symm) (Er.pi12 (p θ h) (q (e':=none::e') θ (l1 θ h)))
  | pi21 _ _ p q => intro e' s θ h; exact .pi21 (p θ h) (q (e':=some _::e') (θ.lift _) (l2 θ h _))
  | pi22 _ _ p q =>
    intro e' s θ h
    exact cast (congrArg (fun K => Er e' _ (.knd (.ar _ _) K)) (kar_sub _ _ θ).symm) (Er.pi22 (p θ h) (q (e':=some _::e') (θ.lift _) (l2 θ h _)))
/-- A new object variable changes nothing. -/
theorem Er.up1 {o : Out (gk e)} (p : Er e t o) : Er (none::e) t.up o := by
  have r := p.ren (e':=none::e) (ρ:=Nat.succ) (fun _ X => X) (fun i σ X h => h)
  rw [Out.ren_sub,Out.sub_var] at r; exact r
theorem Er.up2 {o : Out (gk e)} (p : Er e t o) (τ : Sk) : Er (some τ::e) t.up (o.ren fun _ X => .s X) :=
  p.ren (e':=some τ::e) (ρ:=Nat.succ) (fun _ X => .s X) (fun i σ X h => by simp only [look,h]; rfl)
/-- An object can be put for an object variable, whatever it is. -/
theorem Er.inst1 {o : Out (gk e)} (p : Er (none::e) t o) (u : Tm) : Er e (t.inst u) o := by
  have r := p.sub (e':=e) (s:=Tm.push u .var) (fun _ X => .var X) (fun i σ X h => by
    cases i with | zero => cases h | succ i => exact .var h)
  rw [Out.sub_var] at r; exact r
theorem Er.inst2 {o : Out (σ.er::gk e)} (p : Er (some σ::e) t o) {D : Con (gk e) σ.er} (q : Er e u (.con σ D)) : Er e (t.inst u) (o.sub (CSub.one D)) :=
  p.sub (e':=e) (s:=Tm.push u .var) (CSub.one D) (fun i τ X h => by
    cases i with
    | zero => cases h; exact q
    | succ i =>
      obtain ⟨⟨σ',X'⟩,h1,h2⟩ := Option.map_eq_some_iff.mp h
      cases h2; exact .var h1)
end FiniteTypes
