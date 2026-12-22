-- maxilism | CC BY 4.0
import RecB

/-! Applications, and the induction over all judgements. Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Loader
variable {G G' G'' : List Kind} {κ a b : Kind} {e e' : Cl} {t u A T : Tm} {σ τ : Sk}

/-- The value of an application of normal constructors. -/
theorem app_img {W s : Nat} (C : Con G (.ar a b)) (D : Con G a) (hC : C.nf = true) (hD : D.nf = true) (kC : C.kw ≤ W) (kD : D.kw ≤ W) (mC : C.m ≤ s) (mD : D.m ≤ s) :
    ∃ N : Con G b, N.nf = true ∧ N.kw ≤ W ∧ N.m ≤ fgh (2*W+3) s + 2*s + 100 ∧ Conv (.app C D) N := by
  cases hl : C.isLam with
  | false => exact ⟨.app C D,by simp only [Con.nf,hl,hC,hD]; rfl,by simp only [Con.kw]; omega,by simp only [Con.m]; omega,.refl _⟩
  | true =>
    cases C with
    | lam B =>
      simp only [Con.kw,Con.m] at kC mC
      obtain ⟨N,n1,n2,n3⟩ := type_bound (w:=W) (s:=s) B D hC hD (by omega) kD (by omega) mD
      exact ⟨N,n1,n2,by have := n3.le.2; omega,(Conv.beta B D).trans ⟨_,n3⟩⟩
    | _ => cases hl

/-- Everything about an application before its normalization. -/
theorem app_core {s W s' : Nat} {Γ : List Tm} {B : Tm} (h : Stp s W s') (p : Inv s W Γ t (.pi A B)) (q : Inv s W Γ u A) :
    ∃ (e : Cl) (E : List (Con (gk e) .st)) (C : Con (gk e) .st) (r r' : Tm), CtxOk s W Γ e E ∧ C.nf = true ∧ C.kw ≤ W ∧
      J s' s' (gk e) E r C ∧ J s' s' (gk e) E r' C.el ∧ Reds r (.app t u) ∧ Reds r' (B.inst u) ∧ r.size ≤ s' ∧ r'.size ≤ s' ∧
      ∀ {t' T' : Tm}, NF (.app t u) t' → NF (B.inst u) T' → Ty e t' T' C ∧
        ∀ σ K D, Er e T' (.knd σ K) → Er e t' (.con σ D) → D.m ≤ s' ∧ D.kw ≤ W := by
  obtain ⟨n1,n2,n3,n4,n5⟩ := h.num; have b := h.big; have ws := h.ws; have w1 := h.w1
  cases p with
  | @mk e E Ct rt qt c nt nT ty nf kw im jt jt' redt redT zt zt' =>
  cases q with
  | @mk e1 E1 Cu ru qu c1 nu nA tyu nfu kwu imu ju ju' redu redA zu zu' =>
    cases c.ctx.symm.trans c1.ctx
    have Jt := jt.up n5 (Nat.le_refl s); have Jt' := jt'.up n5 (Nat.le_refl s); have Ju := ju.up n5 (Nat.le_refl s)
    have R : Reds (.app rt ru) (.app t u) := .app redt redu
    have R' : Reds (.cod qt ru) (B.inst u) := (Reds.cod redT redu).trans (.step (.cod A B u) (.refl _))
    -- values of constructors
    have img : ∀ {t' T' : Tm}, NF (.app t u) t' → NF (B.inst u) T' → ∀ σ K D, Er e T' (.knd σ K) → Er e t' (.con σ D) → D.m ≤ s' ∧ D.kw ≤ W := by
      intro t' T' ht hT σ K D h1 h2
      rcases ty.app_im hT.1 h1 (fun _ => ⟨_,tyu⟩) with ⟨K',Dt,k1,k2⟩|⟨τ,K',KA,Dt,Du,k1,k2,k3,k4⟩
      · obtain ⟨C',a1,a2,a3⟩ := (Er.app1 (u:=u) k2).con_nf ht
        cases h2.det a1
        have e := nf_unique a3 (k2.nf nt).1 a2
        have := im _ _ _ k1 k2
        rw [← e]; exact ⟨by omega,this.2⟩
      · obtain ⟨C',a1,a2,a3⟩ := (Er.app2 k2 k4).con_nf ht
        cases h2.det a1
        have i1 := im _ _ _ k1 k2; have i2 := imu _ _ _ k3 k4
        obtain ⟨N,b1,b2,b3,b4⟩ := app_img (W:=W) (s:=s) (a:=τ.er) (b:=σ.er) Dt Du (k2.nf nt).1 (k4.nf nu).1 i1.2 i2.2 i1.1 i2.1
        have e := nf_unique (a3.symm.trans b4) a2 b1
        rw [e]; exact ⟨by omega,b2⟩
    rcases ty.app tyu nf nfu with ⟨C,rfl,fin⟩|⟨σ,KA,CB,K,D,rfl,hA,hD,c3,fin⟩
    · simp only [Con.kw] at kw; simp only [Con.nf,Bool.and_eq_true] at nf
      exact ⟨e,E,C,.app rt ru,.cod qt ru,c,nf.2,by omega,.deep (.app Jt Ju) (by omega),.deep (.cod Jt' Ju) (by omega),R,R',
        by simp only [Tm.size]; omega,by simp only [Tm.size]; omega,fun ht hT => ⟨fin ht hT.1,img ht hT⟩⟩
    · have i := imu _ _ _ hA hD
      have l := jt.le; simp only [Con.m] at l
      simp only [Con.kw] at kw; simp only [Con.nf,Bool.and_eq_true] at nf
      have nD := (hD.nf nu).1
      obtain ⟨N1,a1,a2,a3⟩ := type_bound (w:=W) (s:=s) KA D nf.1 nD (by omega) i.2 (by omega) i.1
      obtain ⟨N,b1,b2,b3⟩ := type_bound (w:=W) (s:=s) CB D nf.2 nD (by omega) i.2 (by omega) i.1
      obtain rfl := nf_unique (Conv.trans (.symm ⟨_,a3⟩) c3) a1 nfu
      exact ⟨e,E,N,.app rt ru,.cod qt ru,c,b1,b2,(J.app2 Jt Ju (by omega) a3 b3 (by omega)).up (Nat.le_refl _) (by omega),
        (J.cod2 Jt' Ju (by omega) a3 b3 (by omega)).up (Nat.le_refl _) (by omega),R,R',
        by simp only [Tm.size]; omega,by simp only [Tm.size]; omega,fun ht hT => ⟨(fin ht hT.1).conv ⟨_,b3⟩,img ht hT⟩⟩
theorem inv_app {s W s' : Nat} {Γ : List Tm} {B t' T' : Tm} (h : Stp s W s') (p : Inv s W Γ t (.pi A B)) (q : Inv s W Γ u A)
    (ht : NF (.app t u) t') (hT : NF (B.inst u) T') : Inv s' (2*W) Γ t' T' := by
  obtain ⟨e,E,C,r,r',c,nf,kw,j,j',R,R',z,z',fin⟩ := app_core h p q
  obtain ⟨ty,im⟩ := fin ht hT
  exact .mk (c.mono h.num.2.2.2.2 (by omega)) ht.2 hT.2 ty nf (by omega) (fun σ K D h1 h2 => ⟨(im σ K D h1 h2).1,by have := (im σ K D h1 h2).2; omega⟩)
    j j' (R.trans ht.1) (R'.trans hT.1) z z'

/-! ### Bounds in terms of the number of rules -/
/-- Bound for all measures of the J-derivations that belong to a judgement with c rules. -/
def Φ (c : Nat) : Nat := fgh (2^(c+100)) (c+100)
theorem Φ_mono {c c' : Nat} (l : c ≤ c') : Φ c ≤ Φ c' :=
  Nat.le_trans (fgh_mono _ (by omega)) (fgh_lvl (Nat.pow_le_pow_right (by decide) (by omega)) (by omega))
theorem two_pow_add (c k : Nat) : 2^(c+k) = 2^c*2^k := Nat.pow_add 2 c k
/-- One more rule. -/
theorem stp {c c' : Nat} (l : c+1 ≤ c') : Stp (Φ c) (2^(c+1)) (Φ c') := by
  have a1 : 2^(c+100) = 2^(c+1)*2^99 := by rw [← Nat.pow_add]
  have a2 : 1 ≤ 2^(c+1) := Nat.one_le_pow _ _ (by decide)
  have a3 : (2:Nat)^10 ≤ 2^99 := Nat.pow_le_pow_right (by decide) (by decide)
  have a4 := Nat.mul_le_mul_left (2^(c+1)) a3
  have a5 : 2^(c+101) = 2^(c+100)*2 := Nat.pow_succ _ _
  have a6 : 2^(c+101) ≤ 2^(c'+100) := Nat.pow_le_pow_right (by decide) (by omega)
  generalize hZ : (2:Nat)^99 = Z at *
  generalize hL : 2^(c+100) = L at *
  generalize hW : 2^(c+1) = W at *
  have big : 500*((c+100)*(c+100)) ≤ Φ c := by
    unfold Φ; rw [hL]; exact Nat.le_trans (f2_big (by omega)) (fgh_lvl (by omega) (by omega))
  have sq := Nat.mul_le_mul_left (c+100) (show 100 ≤ c+100 by omega)
  have low : L ≤ Φ c := by
    unfold Φ; rw [hL]; exact Nat.le_trans (by rw [← hL]; exact fgh2_pow (by omega)) (fgh_lvl (by omega) (by omega))
  refine ⟨by omega,a2,by omega,?_⟩
  have g : 100 ≤ fgh (2*W+3) (Φ c) := Nat.le_trans (by omega) (fgh_ge _ _)
  refine Nat.le_trans (f2_big g) (Nat.le_trans (fgh_lvl (j:=2*W+3) (by omega) (by omega)) (Nat.le_trans (fgh_two (by omega)) ?_))
  refine Nat.le_trans (fgh_lvl (j:=L) (by omega) (by omega)) ?_
  have e : Φ c = fgh L (c+100) := by unfold Φ; rw [hL]
  rw [e]
  refine Nat.le_trans (fgh_two (by omega)) (Nat.le_trans (fgh_lvl (j:=2^(c'+100)) (by omega) (by omega)) (fgh_mono _ (by omega)))
theorem Rcd.pos {c : Nat} {Γ : List Tm} (p : Rcd c Γ t T) : 1 ≤ c := by cases p <;> omega
theorem Wd_mono {c c' : Nat} (l : c ≤ c') : 2^(c+1) ≤ 2^(c'+1) := Nat.pow_le_pow_right (by decide) (by omega)
theorem dbl (c : Nat) : 2*2^(c+1) = 2^(c+1+1) := by rw [Nat.pow_succ 2 (c+1)]; omega
/-- The invariant holds for every judgement. -/
theorem rcd_inv {c : Nat} {Γ : List Tm} (p : Rcd c Γ t T) : Inv (Φ c) (2^(c+1)) Γ t T := by
  have up : ∀ {c c' : Nat} {Γ : List Tm} {t T : Tm}, Inv (Φ c') (2*2^(c+1)) Γ t T → c+1 ≤ c' → Inv (Φ c') (2^(c'+1)) Γ t T := fun {c c'} {_ _ _} p l =>
    p.mono (Nat.le_refl _) (by rw [dbl]; exact Wd_mono l)
  have mo : ∀ {c c' : Nat} {Γ : List Tm} {t T : Tm}, Inv (Φ c) (2^(c+1)) Γ t T → c ≤ c' → Inv (Φ c') (2^(c'+1)) Γ t T := fun p l => p.mono (Φ_mono l) (Wd_mono l)
  induction p with
  | ax =>
    refine inv_ax ?_ (Nat.one_le_pow _ _ (by decide))
    have := (stp (c:=0) (c':=1) (Nat.le_refl _)).num; have b := (stp (c:=0) (c':=1) (Nat.le_refl _)).big; omega
  | @app n m _ _ _ _ _ _ _ _ _ h1 h2 ih ih' =>
    exact up (c:=max n m) (inv_app (stp (by omega)) (mo ih (Nat.le_max_left _ _)) (mo ih' (Nat.le_max_right _ _)) h1 h2) (by omega)
  | @weak n m _ _ _ _ _ _ _ h ih ih' =>
    exact up (c:=max n m) (inv_weak (stp (by omega)) (mo ih (Nat.le_max_left _ _)) (mo ih' (Nat.le_max_right _ _)) h) (by omega)
  | lam _ ih => exact up (inv_lam (stp (Nat.le_refl _)) ih) (Nat.le_refl _)
  | pi _ h ih => exact up (inv_pi (stp (Nat.le_refl _)) ih h) (Nat.le_refl _)
  | var _ h ih => exact up (inv_var (stp (Nat.le_refl _)) ih h) (Nat.le_refl _)

/-! ### The interface -/
theorem gk_le (e : Cl) : (gk e).length ≤ e.length := by
  induction e with | nil => exact Nat.le_refl _ | cons o e ih => cases o <;> simp only [gk,List.length_cons] <;> omega
theorem CtxOk.lens {s W : Nat} {Γ : List Tm} {E : List (Con (gk e) .st)} (p : CtxOk s W Γ e E) : e.length = Γ.length ∧ E.length = Γ.length := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | ob _ _ _ _ _ _ _ ih => simp only [List.length_cons]; omega
  | cn _ _ _ _ _ _ _ _ ih => simp only [List.length_cons,List.length_map]; omega
theorem CtxOk.bds {s W : Nat} {Γ : List Tm} {E : List (Con (gk e) .st)} (p : CtxOk s W Γ e E) : (∀ κ ∈ gk e, κ.w ≤ W) ∧ ∀ A ∈ E, A.m ≤ s := by
  induction p with
  | nil => exact ⟨fun _ h => by (cases h),fun _ h => by cases h⟩
  | ob _ _ _ _ _ _ j ih =>
    refine ⟨ih.1,fun A h => ?_⟩
    have l := j.le; simp only [Con.m] at l
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact ih.2 A h
  | cn _ _ _ _ k _ _ j ih =>
    have l := j.le; simp only [Con.m] at l
    refine ⟨fun κ h => ?_,fun A h => ?_⟩
    · rcases List.mem_cons.mp h with rfl|h
      · exact k
      · exact ih.1 κ h
    · rcases List.mem_cons.mp h with rfl|h
      · omega
      · obtain ⟨B,h',rfl⟩ := List.mem_map.mp h
        rw [Con.wk,Con.m_ren]; exact ih.2 B h'
theorem CtxOk.bd {s W k : Nat} {Γ : List Tm} {E : List (Con (gk e) .st)} (p : CtxOk s W Γ e E) {r : Tm} {C : Con (gk e) .st} (l : s ≤ k) (hk : 100 ≤ k) (w : 100*W+200 ≤ k)
    (g : Γ.length ≤ k) (z : r.size ≤ k) (j : J k k (gk e) E r C) : Bd k r := by
  have a := p.lens; have b := p.bds; have c := gk_le e
  exact ⟨hk,gk e,E,C,by omega,fun κ h => by have := b.1 κ h; omega,by omega,fun A h => Nat.le_trans (b.2 A h) l,z,j⟩
theorem CtxOk.raws {s W k : Nat} {Γ : List Tm} {E : List (Con (gk e) .st)} (p : CtxOk s W Γ e E) (l : s ≤ k) (hk : 100 ≤ k) (w : 100*W+200 ≤ k) (g : Γ.length ≤ k) :
    ∀ A ∈ Γ, ∃ a, Reds a A ∧ Bd k a := by
  induction p with
  | nil => intro _ h; cases h
  | ob c _ _ _ r z j ih =>
    intro A h; simp only [List.length_cons] at g
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,r,c.bd l hk w (by omega) (Nat.le_trans z l) (j.up l l)⟩
    · exact ih (by omega) A h
  | cn c _ _ _ _ r z j ih =>
    intro A h; simp only [List.length_cons] at g
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,r,c.bd l hk w (by omega) (Nat.le_trans z l) (j.up l l)⟩
    · exact ih (by omega) A h
theorem Rcd.len {c : Nat} {Γ : List Tm} (p : Rcd c Γ t T) : Γ.length ≤ c := by
  induction p <;> (try simp only [List.length_cons,List.length_nil] at *) <;> omega
theorem Φ_big (c : Nat) : 1000 ≤ Φ c ∧ 100*2^(c+1)+200 ≤ Φ c ∧ c ≤ Φ c := by
  have s := stp (Nat.le_refl (c+1))
  have a5 : c+1 < 2^(c+1) := Nat.lt_two_pow_self
  have low : 2^(c+100) ≤ Φ c := Nat.le_trans (fgh2_pow (by omega)) (fgh_lvl (Nat.le_trans (by omega : 2 ≤ c+100) (Nat.le_of_lt Nat.lt_two_pow_self)) (by omega))
  have a1 : 2^(c+100) = 2^(c+1)*2^99 := by rw [← Nat.pow_add]
  have a4 := Nat.mul_le_mul_left (2^(c+1)) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 10 ≤ 99 by decide))
  exact ⟨s.big,by omega,by have := s.ws; omega⟩
/-- Every judgement of Loader's calculus has raw versions with derivations in J whose measures are bounded by Φ of the number of rules. -/
theorem rcd_bd {c : Nat} {Γ : List Tm} {t T : Tm} (p : Rcd c Γ t T) :
    (∃ r, Reds r t ∧ Bd (Φ c) r) ∧ (∃ q, Reds q T ∧ Bd (Φ c) q) ∧ ∀ A ∈ Γ, ∃ a, Reds a A ∧ Bd (Φ c) a := by
  have b := Φ_big c; have g := Rcd.len p
  cases rcd_inv p with
  | mk c n n' ty nf kw im j j' r r' z z' =>
    exact ⟨⟨_,r,c.bd (Nat.le_refl _) (by omega) b.2.1 (by omega) z j⟩,⟨_,r',c.bd (Nat.le_refl _) (by omega) b.2.1 (by omega) z' j'⟩,c.raws (Nat.le_refl _) (by omega) b.2.1 (by omega)⟩
/-- The same for the two terms that the application rule normalizes. -/
theorem app_bd {c c' : Nat} {Γ : List Tm} {t u A B : Tm} (p : Rcd c Γ t (.pi A B)) (q : Rcd c' Γ u A) :
    (∃ r, Reds r (.app t u) ∧ Bd (Φ (c+c'+1)) r) ∧ ∃ r, Reds r (B.inst u) ∧ Bd (Φ (c+c'+1)) r := by
  have b := Φ_big (c+c'+1); have g := Rcd.len p
  have s := stp (show max c c'+1 ≤ c+c'+1 by omega)
  have w := Wd_mono (show max c c' ≤ c+c'+1 by omega)
  obtain ⟨e,E,C,r,r',k,nf,kw,j,j',R,R',z,z',_⟩ := app_core s ((rcd_inv p).mono (Φ_mono (Nat.le_max_left c c')) (Wd_mono (Nat.le_max_left c c')))
    ((rcd_inv q).mono (Φ_mono (Nat.le_max_right c c')) (Wd_mono (Nat.le_max_right c c')))
  exact ⟨⟨r,R,k.bd s.num.2.2.2.2 (by omega) (by omega) (by omega) z j⟩,⟨r',R',k.bd s.num.2.2.2.2 (by omega) (by omega) (by omega) z' j'⟩⟩
end FiniteTypes
