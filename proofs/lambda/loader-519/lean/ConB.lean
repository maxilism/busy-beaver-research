-- maxilism | CC BY 4.0
import ConA
import Arith

/-! Normalization of constructors with costs: the normal form of C[D], for normal C and D whose kinds have width
    at most w, is reached by a conversion of cost f_{2w+3}(size). Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
variable {G G' G'' : List Kind} {κ a b : Kind}

/-- Largest width of a kind in C. -/
def Con.kw : {G : List Kind} → {κ : Kind} → Con G κ → Nat
  | _, κ, .var _ => κ.w
  | _, .ar a b, .lam C => max (a.w+b.w) C.kw
  | _, _, .app C D => max C.kw D.kw
  | _, _, .fn _ A B => max A.kw B.kw
  | _, _, .all κ C => max κ.w C.kw
theorem Con.kw_ren (C : Con G κ) (θ : CRen G G') : (C.ren θ).kw = C.kw := by
  induction C generalizing G' with
  | var => rfl
  | lam C ih => simp only [Con.ren,Con.kw,ih]
  | app C D p q => simp only [Con.ren,Con.kw,p,q]
  | fn q A B p q => simp only [Con.ren,Con.kw,p,q]
  | all κ C ih => simp only [Con.ren,Con.kw,ih]
theorem Con.w_kw (C : Con G κ) : κ.w ≤ C.kw := by
  induction C with
  | var => exact Nat.le_refl _
  | lam C ih => exact Nat.le_max_left _ _
  | app C D p q => simp only [Con.kw,Kind.w] at *; omega
  | fn q A B p q => simp only [Con.kw]; omega
  | all κ C ih => simp only [Con.kw]; omega
theorem Con.kw_m (C : Con G κ) : 100*C.kw ≤ C.m := by
  induction C with
  | var => exact Nat.le_refl _
  | lam C ih => have := C.w_le; simp only [Con.kw,Con.m]; omega
  | app C D p q => simp only [Con.kw,Con.m]; omega
  | fn q A B p q => simp only [Con.kw,Con.m]; omega
  | all κ C ih => simp only [Con.kw,Con.m]; omega

/-- θ replaces variables by variables or by normal constructors of a kind of width ≤ v. -/
def Sml (v w s : Nat) (θ : CSub G G') : Prop :=
  ∀ κ (X : CV G κ), (∃ Y, θ κ X = .var Y) ∨ (κ.w ≤ v ∧ (θ κ X).nf = true ∧ (θ κ X).kw ≤ w ∧ (θ κ X).m ≤ s)
theorem Sml.lift {v w s : Nat} {θ : CSub G G'} (h : Sml v w s θ) (a : Kind) : Sml v w s (θ.lift a) := fun κ X => by
  cases X with
  | z => exact .inl ⟨.z,rfl⟩
  | s X => rcases h _ X with ⟨Y,e⟩|⟨h1,h2,h3,h4⟩
           · exact .inl ⟨.s Y,by simp only [CSub.lift,e]; rfl⟩
           · exact .inr ⟨h1,by simp only [CSub.lift,Con.nf_ren,h2],by simp only [CSub.lift,Con.kw_ren,h3],by simp only [CSub.lift,Con.m_ren,h4]⟩

/-- The claim for variables of kinds of width ≤ v. -/
def NS (w v : Nat) : Prop := ∀ {G : List Kind} {κ : Kind} (C : Con G κ), C.nf = true → C.kw ≤ w → ∀ {G' : List Kind} (θ : CSub G G') (s : Nat),
    Sml v w s θ → 100*w ≤ s → 100 ≤ s →
    ∃ N : Con G' κ, N.nf = true ∧ N.kw ≤ w ∧ Cv (rep (fgh (2*v+2)) C.m s) (C.sub θ) N ∧ (C.isLam = false → N.isLam = false ∨ κ.w ≤ v)

theorem f2_big {n : Nat} (h : 100 ≤ n) : 500*(n*n) ≤ fgh 2 n := by
  rw [fgh_2,← Nat.mul_assoc]
  refine Nat.mul_le_mul_right n ?_
  have e : 2^n = 2^(n-10)*2^10 := by rw [← Nat.pow_add]; congr 1; omega
  have : n-10+1 ≤ 2^(n-10) := Nat.lt_two_pow_self
  rw [e]; omega

theorem norm_step (w v : Nat) (ih : ∀ v', v = v'+1 → NS w v') : NS w v := by
  unfold NS
  obtain ⟨g,hg⟩ : ∃ g, g = fgh (2*v+2) := ⟨_,rfl⟩
  rw [← hg]
  intro G κ C
  have g3 : ∀ {n : Nat}, 100 ≤ n → 3*n ≤ g n := fun {n} h => by
    rw [hg]
    refine Nat.le_trans ?_ (fgh_lvl (i:=2) (by omega) (by omega))
    refine Nat.le_trans ?_ (f2_big h)
    have := Nat.mul_le_mul_right n h; omega
  have rl : ∀ {k k' : Nat}, k ≤ k' → ∀ s, rep g k s ≤ rep g k' s := fun l s => by rw [hg]; exact rep_le _ l s
  have ge : ∀ (k s : Nat), s ≤ rep g k s := fun k s => by rw [hg]; exact rep_le (2*v+2) (Nat.zero_le k) s
  have up : ∀ {k k' x s : Nat}, k+1 ≤ k' → x ≤ g (rep g k s) → x ≤ rep g k' s := fun l h => Nat.le_trans h (rl l _)
  induction C with
  | @var G κ X =>
    intro _ hk G' θ s hθ hs _
    have hk : κ.w ≤ w := hk
    rcases hθ _ X with ⟨Y,e⟩|⟨h1,h2,h3,h4⟩
    · refine ⟨.var Y,rfl,hk,?_,fun _ => .inl rfl⟩
      rw [Con.sub,e]
      exact .mono (.refl _) (Nat.le_trans (by simp only [Con.m]; omega) (ge _ _))
    · exact ⟨θ _ X,h2,h3,.mono (.refl _) (Nat.le_trans h4 (ge _ _)),fun _ => .inr h1⟩
  | @lam G a b C ih' =>
    intro hn hk G' θ s hθ hs h1
    simp only [Con.kw] at hk
    obtain ⟨N,n1,n2,n3,_⟩ := ih' hn (by omega) (θ.lift _) s (hθ.lift _) hs h1
    refine ⟨.lam N,n1,by simp only [Con.kw]; omega,.mono n3.lam (up (k:=C.m) (by have := a.w_pos; simp only [Con.m]; omega) ?_),fun h => by cases h⟩
    have := ge C.m s; have := g3 (n:=rep g C.m s) (by omega); omega
  | @app G a b C D p q =>
    intro hn hk G' θ s hθ hs h1
    simp only [Con.kw] at hk
    simp only [Con.nf,Bool.and_eq_true,Bool.not_eq_true'] at hn
    obtain ⟨N,n1,n2,n3,n4⟩ := p hn.1.2 (by omega) θ s hθ hs h1
    obtain ⟨N',m1,m2,m3,_⟩ := q hn.2 (by omega) θ s hθ hs h1
    obtain ⟨n,en⟩ : ∃ n, n = rep g (max C.m D.m) s := ⟨_,rfl⟩
    have c1 := n3.mono (rl (Nat.le_max_left C.m D.m) s)
    have c2 := m3.mono (rl (Nat.le_max_right C.m D.m) s)
    rw [← en] at c1 c2
    have hsn : s ≤ n := by rw [en]; exact ge _ _
    have cm : max C.m D.m+1 ≤ (Con.app C D).m := by simp only [Con.m]; omega
    have u2 : ∀ {x : Nat}, x ≤ g n → x ≤ rep g (Con.app C D).m s := fun h => up cm (by rw [← en]; exact h)
    by_cases hl : N.isLam = true
    · have wk : (Kind.ar a b).w ≤ v := (n4 hn.1.1).resolve_left (by rw [hl]; decide)
      simp only [Kind.w] at wk
      have wb := b.w_pos; have wa := a.w_pos
      obtain ⟨v',rfl⟩ : ∃ v', v = v'+1 := ⟨v-1,by omega⟩
      cases N with
      | lam B =>
        have e1 := c1.le.2; have e2 := c2.le.2
        simp only [Con.m] at e1
        simp only [Con.kw] at n2
        obtain ⟨F,f1,f2,f3,_⟩ := ih v' rfl B n1 (by omega) (CSub.one N') n (fun κ X => by
          cases X with
          | z => exact .inr ⟨by omega,m1,m2,e2⟩
          | s X => exact .inl ⟨X,rfl⟩) (by omega) (by omega)
        obtain ⟨y,ey⟩ : ∃ y, y = fgh (2*v'+3) n := ⟨_,rfl⟩
        have f3 := f3.mono (fgh_rep (j:=2*v'+2) (by omega))
        rw [show fgh (2*v'+2+1) n = y from ey.symm] at f3
        have e3 := f3.le.1
        refine ⟨F,f1,f2,.mono (.trans (.app c1 c2) (.trans (.beta B N') f3)) (u2 ?_),fun _ => .inr (by omega)⟩
        have o := objc_le a
        have sq : a.w*a.w ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
        have y2 : fgh 2 n ≤ y := by rw [ey]; exact fgh_lvl (by omega) (by omega)
        have big := f2_big (n:=n) (by omega)
        have nn := Nat.mul_le_mul_right n (show 100 ≤ n by omega)
        have y3 : 500*y ≤ fgh 2 y := Nat.le_trans (Nat.mul_le_mul_left 500 (Nat.le_mul_of_pos_left y (by omega))) (f2_big (by omega))
        have y4 : fgh 2 y ≤ fgh (2*v'+4) n := Nat.le_trans (fgh_lvl (i:=2) (j:=2*v'+3) (by omega) (by omega)) (by rw [ey]; exact fgh_two (by omega))
        refine Nat.le_trans ?_ (show fgh (2*v'+4) n ≤ g n by rw [hg]; exact Nat.le_refl _)
        refine Nat.le_trans ?_ y4
        change (B.inst N').m ≤ y at e3
        omega
      | _ => cases hl
    · have hl : N.isLam = false := by simpa using hl
      refine ⟨.app N N',by simp only [Con.nf,hl,n1,m1]; rfl,by simp only [Con.kw]; omega,.mono (.app c1 c2) (u2 ?_),fun _ => .inl rfl⟩
      have := g3 (n:=n) (by omega); omega
  | fn t A B p q =>
    intro hn hk G' θ s hθ hs h1
    simp only [Con.kw] at hk
    simp only [Con.nf,Bool.and_eq_true] at hn
    obtain ⟨N,n1,n2,n3,_⟩ := p hn.1 (by omega) θ s hθ hs h1
    obtain ⟨N',m1,m2,m3,_⟩ := q hn.2 (by omega) θ s hθ hs h1
    obtain ⟨n,en⟩ : ∃ n, n = rep g (max A.m B.m) s := ⟨_,rfl⟩
    have c1 := n3.mono (rl (Nat.le_max_left A.m B.m) s)
    have c2 := m3.mono (rl (Nat.le_max_right A.m B.m) s)
    rw [← en] at c1 c2
    have hsn : s ≤ n := by rw [en]; exact ge _ _
    have u2 : ∀ {x : Nat}, x ≤ g n → x ≤ rep g (Con.fn t A B).m s := fun h => up (k:=max A.m B.m) (by simp only [Con.m]; omega) (by rw [← en]; exact h)
    refine ⟨.fn t N N',by simp only [Con.nf,n1,m1]; rfl,by simp only [Con.kw]; omega,.mono (.fn t c1 c2) (u2 ?_),fun _ => .inl rfl⟩
    have := g3 (n:=n) (by omega); omega
  | all κ C ih' =>
    intro hn hk G' θ s hθ hs h1
    simp only [Con.kw] at hk
    obtain ⟨N,n1,n2,n3,_⟩ := ih' hn (by omega) (θ.lift _) s (hθ.lift _) hs h1
    refine ⟨.all κ N,n1,by simp only [Con.kw]; omega,.mono (.all κ n3) (up (k:=C.m) (by simp only [Con.m]; omega) ?_),fun _ => .inl rfl⟩
    have := ge C.m s; have := g3 (n:=rep g C.m s) (by omega); omega
theorem norm_sub (w v : Nat) : NS w v := by
  induction v with
  | zero => exact norm_step w 0 fun v' h => by omega
  | succ v ih => exact norm_step w (v+1) fun v' h => by cases h; exact ih

/-- Normalization of C[D] with an explicit cost. -/
theorem type_bound {w s : Nat} (C : Con (a::G) κ) (D : Con G a) (hC : C.nf = true) (hD : D.nf = true) (kC : C.kw ≤ w) (kD : D.kw ≤ w) (mC : C.m ≤ s) (mD : D.m ≤ s) :
    ∃ N : Con G κ, N.nf = true ∧ N.kw ≤ w ∧ Cv (fgh (2*w+3) s) (C.inst D) N := by
  let u := max C.kw D.kw
  have k1 := C.kw_m; have k2 := D.kw_m
  have k3 := C.w_kw; have k4 := κ.w_pos
  obtain ⟨N,n1,n2,n3,_⟩ := norm_sub u u C hC (Nat.le_max_left _ _) (CSub.one D) s (fun κ X => by
    cases X with
    | z => exact .inr ⟨Nat.le_trans D.w_kw (Nat.le_max_right _ _),hD,Nat.le_max_right _ _,mD⟩
    | s X => exact .inl ⟨X,rfl⟩) (by omega) (by omega)
  refine ⟨N,n1,by omega,.mono n3 (Nat.le_trans (rep_le _ mC s) (fgh_lvl (i:=2*u+3) (by omega) (by omega)))⟩
end FiniteTypes
