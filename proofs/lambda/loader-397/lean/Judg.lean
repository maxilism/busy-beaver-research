-- maxilism | CC BY 4.0
import CandC

/-! The typing system J for raw terms (Curry style: types are constructors, terms carry raw annotations),
    conversion with costs, and the soundness of conversion. Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}

/-- C and D are convertible, at cost n. The cost bounds the sizes of all constructors on the way, and
    the height of the proof in the calculus that C and D have the same members. -/
inductive Cv : Nat → {G : List Kind} → {κ : Kind} → Con G κ → Con G κ → Prop where
  | refl {G : List Kind} {κ : Kind} (C : Con G κ) : Cv C.m C C
  | symm {n : Nat} {G : List Kind} {κ : Kind} {C D : Con G κ} : Cv n C D → Cv (n+10) D C
  | trans {n n' : Nat} {G : List Kind} {κ : Kind} {C D E : Con G κ} : Cv n C D → Cv n' D E → Cv (n+n'+20) C E
  | mono {n n' : Nat} {G : List Kind} {κ : Kind} {C D : Con G κ} : Cv n C D → n ≤ n' → Cv n' C D
  | beta {G : List Kind} {a b : Kind} (C : Con (a::G) b) (D : Con G a) :
      Cv (C.m + 2*D.m + (C.inst D).m + objc a + 200) (.app (.lam C) D) (C.inst D)
  | lam {n : Nat} {G : List Kind} {a b : Kind} {C C' : Con (a::G) b} : Cv n C C' → Cv (n+100*a.w) (.lam C) (.lam C')
  | app {n n' : Nat} {G : List Kind} {a b : Kind} {C C' : Con G (.ar a b)} {D D' : Con G a} :
      Cv n C C' → Cv n' D D' → Cv (n+n'+100) (.app C D) (.app C' D')
  | fn {n n' : Nat} {G : List Kind} (q : Bool) {A A' B B' : Con G .st} : Cv n A A' → Cv n' B B' → Cv (n+n'+100) (.fn q A B) (.fn q A' B')
  | all {n : Nat} {G : List Kind} (κ : Kind) {C C' : Con (κ::G) .st} : Cv n C C' → Cv (n+100*κ.w+100) (.all κ C) (.all κ C')
theorem Cv.le {n : Nat} {C D : Con G κ} (c : Cv n C D) : C.m ≤ n ∧ D.m ≤ n := by
  induction c with
  | refl => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | symm _ ih => omega
  | trans _ _ p q => omega
  | mono _ l ih => omega
  | @beta G a b C D => have := D.w_le; simp only [Con.m]; omega
  | lam _ ih => simp only [Con.m]; omega
  | app _ _ p q => simp only [Con.m]; omega
  | fn q _ _ p q => simp only [Con.m]; omega
  | all κ _ ih => simp only [Con.m]; omega

theorem Prv.iffTrans {d : Nat} {A B D : Form g} (l : sz B + 4 ≤ M) (p : Prv M P d Γ (A.iffF B)) (q : Prv M P d Γ (B.iffF D)) : Prv M P (d+10) Γ (A.iffF D) := by
  refine .bySz fun z => ?_
  rw [sz_iff] at z
  refine .have' (d:=d+9) (A.iffF B) (by rw [sz_iff]; omega) (.mono p (by omega)) ?_
  refine .have' (d:=d+8) (B.iffF D) (by rw [sz_iff]; omega) (.mono (q.thin fun _ h => .tail _ h) (by omega)) ?_
  refine .mono (.iffI (d:=4) ?_ ?_) (by omega)
  · exact .iff1 (d:=2) (a:=B) (.tail _ (.head _)) (.iff1 (d:=0) (a:=A) (.tail _ (.tail _ (.head _))) (.hyp (.head _)))
  · exact .iff2 (d:=2) (b:=B) (.tail _ (.tail _ (.head _))) (.iff2 (d:=0) (b:=D) (.tail _ (.head _)) (.hyp (.head _)))

/-- Convertible constructors have the same members. -/
theorem cv_iff {n d : Nat} {C D : Con G κ} (c : Cv n C D) {g : Ctx} {Γ : Hyps g} (ρ : Env G g) (l : 6*n + 200 ≤ M) (r : Args κ g) (z : VN g) :
    Prv M P (d+n) Γ ((I sys C ρ r z).iffF (I sys D ρ r z)) := by
  induction c generalizing g d with
  | refl C => exact .mono (.iffRefl (d:=0)) (by have := C.w_le; have := Kind.w_pos ‹_›; omega)
  | symm c ih => exact .mono (.iffSymm (ih (d:=d) ρ (by omega) r z)) (by omega)
  | @trans n n' G κ C D E c c' p q =>
    have := sz_I sys D ρ r z; have := c.le
    exact .mono (.iffTrans (d:=d+n+n') (by omega) (.mono (p (d:=d) ρ (by omega) r z) (by omega)) (.mono (q (d:=d) ρ (by omega) r z) (by omega))) (by omega)
  | mono c l ih => exact .mono (ih (d:=d) ρ (by omega) r z) (by omega)
  | beta C D => exact .mono (beta_iff (S:=sys) (d:=d) C D ρ (by omega) r z) (by omega)
  | lam c ih => cases r with | cons x r => exact .mono (ih (d:=d) (.cons x ρ) (by omega) r z) (by omega)
  | @app n n' G a b C C' D D' c c' p q =>
    have e1 := c.le; have e2 := c'.le; have w := C.w_le; have wp := a.w_pos
    simp only [Kind.w] at w
    rw [I_app,I_app]
    refine .mono (.cEx (.cConj (d:=d+max n (n'+4*a.w+20)) ?_ (.mono (p (d:=d) _ (by omega) _ _) (by omega)))) (by omega)
    refine .mono (.cRep (d:=d+n') (s:=n') (fun _ _ _ => Nat.le_trans (cls_Le sys _ _ _ _ _) e2.1)
      (fun _ _ _ => Nat.le_trans (cls_Le sys _ _ _ _ _) e2.2) (by omega) ?_) (by omega)
    intro h σ Θ r z _
    exact q _ (by omega) r z
  | @fn n n' G q A A' B B' c c' p t =>
    simp only [I]
    have := c.le.1; have wA := A.w_le; simp only [Kind.w] at wA
    refine .mono (.cConj (d:=d+n+n'+46) (.mono (.iffRefl (d:=0)) (by omega)) (.cAll (d:=d+n+n'+36) (.cAll (d:=d+n+n'+26)
      (.cImp (d:=d+n+n'+13) (.mono (p (d:=d) _ (by omega) _ _) (by omega)) (.cImp (d:=d+n+n') (.mono (.iffRefl (d:=0)) (by omega))
        (.mono (t (d:=d) _ (by omega) _ _) (by omega))))))) (by omega)
  | @all n G κ C C' c ih =>
    simp only [I]
    have := c.le.1; have wA := C.w_le; simp only [Kind.w] at wA
    exact .mono (.cConj (d:=d+n+23) (.mono (.iffRefl (d:=0)) (by omega)) (.cAll (d:=d+n+13) (.cImp (d:=d+n) (.mono (.iffRefl (d:=0)) (by omega))
      (.mono (ih (d:=d) _ (by omega) _ _) (by omega))))) (by omega)

/-- J m d G E r C: the raw term r has type C, in a context with type variables of the kinds G and term
    variables of the types E. d bounds the depth of the derivation, m the measure of every constructor in it. -/
inductive J (m : Nat) : Nat → (G : List Kind) → List (Con G .st) → Tm → Con G .st → Prop where
  | star {G : List Kind} {E : List (Con G .st)} (C : Con G .st) : C.el.el.m ≤ m → J m 0 G E .star C.el.el
  | box {G : List Kind} {E : List (Con G .st)} (C : Con G .st) : C.el.el.m ≤ m → J m 0 G E .box C.el.el
  | var {G : List Kind} {E : List (Con G .st)} {i : Nat} {A : Con G .st} : E[i]? = some A → A.m ≤ m → J m 0 G E (.var i) A
  | app {d : Nat} {G : List Kind} {E : List (Con G .st)} {r u : Tm} {A B : Con G .st} :
      J m d G E r (.fn false A B) → J m d G E u A → J m (d+1) G E (.app r u) B
  | lam {d : Nat} {G : List Kind} {E : List (Con G .st)} {r t : Tm} {A B : Con G .st} :
      J m d G E r A.el → J m d G (A::E) t B → (Con.fn false A B).m ≤ m → J m (d+1) G E (.lam r t) (.fn false A B)
  | pi {d : Nat} {G : List Kind} {E : List (Con G .st)} {r t : Tm} {A B : Con G .st} :
      J m d G E r A.el → J m d G (A::E) t B.el → (Con.fn false A B).el.m ≤ m → J m (d+1) G E (.pi r t) (Con.fn false A B).el
  | cod {d : Nat} {G : List Kind} {E : List (Con G .st)} {q u : Tm} {A B : Con G .st} :
      J m d G E q (Con.fn false A B).el → J m d G E u A → J m (d+1) G E (.cod q u) B.el
  | inst {d : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {κ : Kind} {C : Con (κ::G) .st} (D : Con G κ) :
      J m d G E r (.all κ C) → D.m ≤ m → (C.inst D).m ≤ m → J m (d+1) G E r (C.inst D)
  | gen {d : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {κ : Kind} {C : Con (κ::G) .st} :
      J m d (κ::G) (E.map (Con.wk κ)) r C → (Con.all κ C).m ≤ m → J m (d+1) G E r (.all κ C)
  | elall {d : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {κ : Kind} {C : Con (κ::G) .st} :
      J m d G E r (.all κ C.el) → (Con.all κ C).el.m ≤ m → J m (d+1) G E r (Con.all κ C).el
  | allel {d : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {κ : Kind} {C : Con (κ::G) .st} :
      J m d G E r (Con.all κ C).el → (Con.all κ C.el).m ≤ m → J m (d+1) G E r (.all κ C.el)
  | conv {d : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {C D : Con G .st} :
      J m d G E r C → Cv m C D → J m (d+1) G E r D
  | weak {d : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {C : Con G .st} (A : Con G .st) :
      J m d G E r C → J m (d+1) G (A::E) r.up C
  | ren {d : Nat} {G G' : List Kind} {E : List (Con G .st)} {r : Tm} {C : Con G .st} (θ : CRen G G') :
      J m d G E r C → J m (d+1) G' (E.map (Con.ren θ)) r (C.ren θ)
  | deep {d d' : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {C : Con G .st} :
      J m d G E r C → d ≤ d' → J m d' G E r C
theorem J.le {m d : Nat} {E : List (Con G .st)} {r : Tm} {C : Con G .st} (p : J m d G E r C) : C.m ≤ m := by
  induction p with
  | star _ l => exact l
  | box _ l => exact l
  | var _ l => exact l
  | app _ _ p q => simp only [Con.m] at p; omega
  | lam _ _ l => exact l
  | pi _ _ l => exact l
  | cod _ _ p q => simp only [Con.m] at *; omega
  | inst _ _ _ l => exact l
  | gen _ l => exact l
  | elall _ l => exact l
  | allel _ l => exact l
  | conv _ c => exact c.le.2
  | weak _ _ ih => exact ih
  | ren θ _ ih => rw [Con.m_ren]; exact ih
  | deep _ _ ih => exact ih
end FiniteTypes
