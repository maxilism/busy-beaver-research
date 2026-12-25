-- maxilism | CC BY 4.0
import AdqC

/-! Adequacy, the rules that change types only, and the main theorem `adq`.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P m D : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}
variable {E : List (Con G .st)} {A B C : Con G .st} {r u t : Tm}

/-- A closed inhabitant of every kind. -/
def dflt : (κ : Kind) → {G : List Kind} → Con G κ
  | .st, _ => .all .st (.var .z)
  | .ar _ b, _ => .lam (dflt b)
theorem dflt_m (κ : Kind) {G : List Kind} : (dflt κ (G:=G)).m ≤ 100*κ.w + 200 := by
  induction κ generalizing G with
  | st => simp only [dflt,Con.m,Kind.w]; omega
  | ar a b p q => have := q (G:=a::G); simp only [dflt,Con.m,Kind.w]; omega

namespace Prv
variable {c : Form g} {d : Nat}
/-- Some candidate of kind κ. -/
theorem withDf (κ : Kind) (ρ : Env G g) (hc : Cands Γ ρ) (l : 300*κ.w+800 ≤ M) (l' : 5 ≤ P) {s : Nat} (hs : 100*κ.w+200 ≤ s)
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (X : V h κ.lv), Ext Γ σ Θ → Cand sys κ X ∈ Θ → Prv M P d Θ (c.ren σ)) :
    Prv M P (d+3*(s*s)+s+200) Γ c := by
  have a := dflt_m κ (G:=G)
  have b := Nat.mul_le_mul (Nat.le_trans a hs) (Nat.le_trans a hs)
  exact .mono (.withOb (d:=d) (dflt κ) ρ hc (by omega) l' (q (wk κ.lv) _ .z Ext.id.more.tail.tail (.head _))) (by omega)
end Prv

theorem cons_vals {ρ : Env G g} {vs : List (VN g)} (hv : Vals Γ E ρ vs) (X : V g κ.lv) : Vals Γ (E.map (Con.wk κ)) (.cons X ρ) vs := by
  refine ⟨by rw [List.length_map]; exact hv.1,fun i A x a b => ?_⟩
  rw [List.getElem?_map] at a
  obtain ⟨B,a',rfl⟩ := Option.map_eq_some_iff.mp a
  have t := hv.2 i B x a' b
  rw [show In (Con.wk κ B) (.cons X ρ) x = In B ρ x from I_wk sys B X ρ .nil x]; exact t

theorem adq_inst {C : Con (κ::G) .st} (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 5 ≤ P) (hC : (Con.all κ C).m ≤ m) (D0 : Con G κ)
    (hD : D0.m ≤ m) (hi : (C.inst D0).m ≤ m) (p : Adq M P D G E r (.all κ C)) : Adq M P (D+kk m) G E r (C.inst D0) := by
  intro g Γ ρ vs z hv hc hz
  have k1 := (kk_ge l).1
  have k2 := Nat.mul_le_mul hD hD
  simp only [Con.m] at hC
  refine .mono (.withOb (d:=D+m+20) D0 ρ hc (by omega) hP ?_) (by have := (kk_ge l).2; omega)
  rw [Form.up,In_ren]
  let Θ : Hyps (κ.lv::g) := Cand sys κ .z::Rep κ .z (cls sys D0 (ρ.ren (wk κ.lv)))::more κ.lv Γ
  have e : Ext Γ (wk κ.lv) Θ := Ext.id.more.tail.tail
  have p1 := p (Γ:=Θ) (ρ.ren (wk κ.lv)) (vs.map fun x => .s x) (.s z) (hv.ext e) (hc.ext e) (Is_mem e hz)
  have s1 := sz_In (.all κ C) (ρ.ren (wk κ.lv)) (.s z)
  have s2 := sz_In (C.inst D0) (ρ.ren (wk κ.lv)) (.s z)
  have s3 := sz_I sys C (.cons .z (ρ.ren (wk κ.lv))) .nil (.s z)
  have s4 := sz_I sys (C.inst D0) (ρ.ren (wk κ.lv)) .nil (.s z)
  simp only [Con.m] at s1
  refine .have' (d:=D+m+19) _ (by omega) (p1.mono (by omega)) ?_
  refine .have' (d:=D+m+18) _ (Nat.le_trans (sz_In _ _ _) (by omega)) (.mono (.allE' (d:=0) (X:=.z) (.head _) (.hyp (.tail _ (.head _)))) (by omega)) ?_
  refine .have' (d:=D+m+17) _ (by rw [sz_iff]; omega) (.mono (inst_iff (S:=sys) (d:=0) C D0 (ρ.ren (wk κ.lv)) .z (.tail _ (.tail _ (.tail _ (.head _)))) (by omega) .nil (.s z)) (by omega)) ?_
  exact .mono (.iff2 (d:=0) (.head _) (.hyp (.tail _ (.head _)))) (by omega)

theorem adq_gen {C : Con (κ::G) .st} (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 5 ≤ P) (hC : (Con.all κ C).m ≤ m)
    (p : Adq M P D (κ::G) (E.map (Con.wk κ)) r C) : Adq M P (D+kk m) G E r (.all κ C) := by
  intro g Γ ρ vs z hv hc hz
  have k1 := (kk_ge l).1; have k3 := (kk_ge l).2
  simp only [Con.m] at hC
  have k2 : C.m*C.m ≤ m*m := Nat.mul_le_mul (by omega) (by omega)
  have w1 := C.w_le; simp only [Kind.w] at w1
  have use : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (X : V h κ.lv), Ext Γ σ Θ → Cand sys κ X ∈ Θ → Prv M P D Θ (In C (.cons X (ρ.ren σ)) (σ z)) :=
    fun σ Θ X e mX => p (.cons X (ρ.ren σ)) (vs.map fun x => σ x) (σ z) (cons_vals (hv.ext e) X) ((hc.ext e).cons mX) (Is_mem e hz)
  refine .mono (.allI' (d:=D+4*(m*m)+m+300) ?_ fun σ Θ X e mX => (use σ Θ X e mX).mono (by omega)) (by omega)
  refine .mono (.withDf (d:=D+m*m+20) (c:=SN z) κ ρ hc (by omega) hP (s:=m) (by omega) fun σ Θ X e mX => ?_) (by omega)
  refine .mono (.haveCC (d:=D+5) C (.cons X (ρ.ren σ)) ((hc.ext e).cons mX) (by omega) hP ?_) (by omega)
  exact .i1 (z:=σ z) (.head _) ((use σ Θ X e mX).thin fun _ h => .tail _ h)

/-- Codes of the same term have the same lengths. -/
theorem snAct {d : Nat} {z w x : VN g} (l : 4 ≤ M) (m : SN z ∈ Γ) (e : .ar (fun v => sys.act true (v z) (v x) (v w)) ∈ Γ) : Prv M P (d+3) Γ (SN w) := by
  refine .snE (d:=d+1) l (.hyp m) (.snI (m:=.z) fun v h => ?_)
  obtain ⟨b,t,h1,h2⟩ := h _ (.head _)
  obtain ⟨t',h3,h4⟩ := h _ (.tail _ (arMem e))
  obtain ⟨_,rfl⟩ := code_inj (h1.symm.trans h3)
  exact ⟨true,t,h4,h2⟩

theorem adq_elall {C : Con (κ::G) .st} (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hC : (Con.all κ C.el).m ≤ m)
    (p : Adq M P D G E r (.all κ C.el)) : Adq M P (D+kk m) G E r (Con.all κ C).el := by
  intro g Γ ρ vs z hv hc hz
  have k1 := (kk_ge l).1; have k3 := (kk_ge l).2
  have s1 := sz_In (.all κ C.el) ρ z
  have s0 := hC
  simp only [Con.m] at hC
  refine .mono (.have' (d:=D+100) _ (by omega) ((p ρ vs z hv hc hz).mono (by omega)) (.have' (d:=D+99) (SN z) (by rw [sz_SN]; omega) (.mono (.allSN (d:=0) (.head _)) (by omega)) ?_)) (by omega)
  refine .mono (.fnI (d:=D+80) (.hyp (.head _)) fun σ Θ a w e ha hw => ?_) (by omega)
  refine .mono (.allI' (d:=D+60) (.mono (snAct (d:=0) (by omega) (e _ (.head _)) hw) (by omega)) fun τ Ξ X e2 mX => ?_) (by omega)
  have e3 := e.comp e2
  have h1 : In (.all κ C.el) ((ρ.ren σ).ren τ) (τ (σ z)) ∈ Ξ := by
    have t := e3.in (.tail _ (.head _)); rw [Env.ren_ren]; exact t
  have h2 : In (.all κ C) ((ρ.ren σ).ren τ) (τ a) ∈ Ξ := e2.in ha
  have s2 := sz_In C.el (.cons X ((ρ.ren σ).ren τ)) (τ (σ z)); simp only [Con.m] at s2
  refine .mono (.have' (d:=D+20) _ (by omega) (.mono (.allE' (d:=0) h1 (.hyp mX)) (by omega)) ?_) (by omega)
  refine .mono (.fnE (d:=4) (q:=true) (A:=C) (a:=τ a) (.head _) (.allE' (d:=0) (.tail _ h2) (.hyp (.tail _ mX))) (.mono (.hyp (.tail _ ?_)) (Nat.zero_le _))) (by omega)
  exact e2 _ hw

theorem adq_allel {C : Con (κ::G) .st} (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 6 ≤ P) (hC : (Con.all κ C).el.m ≤ m)
    (p : Adq M P D G E r (Con.all κ C).el) : Adq M P (D+kk m) G E r (.all κ C.el) := by
  intro g Γ ρ vs z hv hc hz
  have k1 := (kk_ge l).1; have k3 := (kk_ge l).2
  have s1 := sz_In (Con.all κ C).el ρ z
  have s0 := hC
  have s3 : (Con.all κ C).m+(Con.all κ C).m+100 ≤ m := hC
  generalize hN : (Con.all κ C).m = N at s3
  have k2 : N*N ≤ m*m := Nat.mul_le_mul (by omega) (by omega)
  refine .mono (.have' (d:=D+m*m+300) _ (by omega) ((p ρ vs z hv hc hz).mono (by omega)) (.have' (d:=D+m*m+299) (SN z) (by rw [sz_SN]; omega) (.mono (.fnSN (d:=0) (.head _)) (by omega)) ?_)) (by omega)
  refine .mono (.haveCC (d:=D+200) (.all κ C) ρ ((hc.sub fun _ h => .tail _ h).sub fun _ h => .tail _ h) (by omega) (by omega) ?_) (by rw [hN]; omega)
  let Θ0 : Hyps g := CC (cls sys (.all κ C) ρ)::SN z::In (Con.all κ C).el ρ z::Γ
  have f0 : Ext Γ (fun v => v) Θ0 := Ext.id.tail.tail.tail
  refine .mono (.xK (d:=D+190) hP fun σ Θ x e hx => ?_) (by omega)
  rw [In_ren]
  refine .mono (.have' (d:=D+180) (In (.all κ C) (ρ.ren σ) x) (Nat.le_trans (sz_In _ _ _) (by omega)) (.mono (.inX (d:=0) (Prv.clsAt (.head _) e) hx) (by omega)) ?_) (by omega)
  refine .mono (.allI' (d:=D+150) (.mono (.hyp (.tail _ (e _ (.tail _ (.head _))))) (Nat.zero_le _)) fun τ Ξ X e2 mX => ?_) (by omega)
  refine .mono (.fnI (d:=D+130) (.mono (.hyp (e2 _ (.tail _ (e _ (.tail _ (.head _)))))) (Nat.zero_le _)) fun ω Ψ a w e3 _ hw => ?_) (by omega)
  have h1 : In (.all κ C) (((ρ.ren σ).ren τ).ren ω) (ω (τ x)) ∈ Ψ := e3.in (e2.in (.head _))
  have h2 : In (Con.all κ C).el (((ρ.ren σ).ren τ).ren ω) (ω (τ (σ z))) ∈ Ψ := e3.in (e2.cons.in (e.in (.tail _ (.tail _ (.head _)))))
  have h3 : Cand sys κ (ω X) ∈ Ψ := e3.of mX (Cand_ren _ _ _)
  refine .mono (.have' (d:=D+100) (In (.all κ C) (((ρ.ren σ).ren τ).ren ω) w) (Nat.le_trans (sz_In _ _ _) (by omega))
    (.mono (.fnE (d:=0) (q:=true) h2 (.hyp h1) (.arith fun v h => ?_)) (by omega)) ?_) (by omega)
  · obtain ⟨t,a1,a2⟩ := h _ hw; exact ⟨t,a1,a2⟩
  · exact .mono (.allE' (d:=0) (.head _) (.hyp (.tail _ h3))) (by omega)

theorem adq_conv {A B : Con G .st} (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (c : Cv m A B) (p : Adq M P D G E r A) : Adq M P (D+kk m) G E r B := by
  intro g Γ ρ vs z hv hc hz
  have k1 := (kk_ge l).1; have k3 := (kk_ge l).2
  have s1 := sz_In A ρ z; have s2 := sz_In B ρ z; have := c.le
  refine .mono (.have' (d:=D+m+10) _ (by omega) ((p ρ vs z hv hc hz).mono (by omega)) (.have' (d:=D+m+9) ((In A ρ z).iffF (In B ρ z)) (by rw [sz_iff]; omega)
    (.mono (cv_iff (d:=0) c ρ (by omega) .nil z) (by omega)) ?_)) (by omega)
  exact .mono (.iff1 (d:=0) (.head _) (.hyp (.tail _ (.head _)))) (by omega)

theorem adq_weak (p : Adq M P D G E r B) : Adq M P D G (A::E) r.up B := by
  intro g Γ ρ vs z hv hc hz
  cases vs with
  | nil => exact absurd hv.1 (by simp)
  | cons x vs =>
    refine p ρ vs z ⟨Nat.succ.inj hv.1,fun i A y a b => hv.2 (i+1) A y a b⟩ hc ?_
    refine cast (congrArg (fun f => Form.ar f ∈ Γ) ?_) hz
    funext v; simp only [Is,List.map]; rw [asg_cons,Tm.up_push]

/-- The part of an environment that a renaming sees. -/
def Env.pull : {G G' : List Kind} → CRen G G' → Env G' g → Env G g
  | [], _, _, _ => .nil
  | _::_, _, θ, ρ => .cons (ρ.get (θ _ .z)) (Env.pull (fun _ X => θ _ (.s X)) ρ)
theorem Env.pull_get (θ : CRen G G') (ρ : Env G' g) (X : CV G κ) : (Env.pull θ ρ).get X = ρ.get (θ _ X) := by
  induction X generalizing G' with
  | z => rfl
  | s X ih => exact ih (fun _ X => θ _ (.s X)) ρ
theorem adq_ren (θ : CRen G G') (p : Adq M P D G E r B) : Adq M P D G' (E.map (Con.ren θ)) r (B.ren θ) := by
  intro g Γ ρ vs z hv hc hz
  have q : ∀ (C : Con G .st) (x : VN g), In (C.ren θ) ρ x = In C (Env.pull θ ρ) x := fun C x =>
    I_CRen sys C θ (Env.pull θ ρ) ρ (fun _ X => (Env.pull_get θ ρ X).symm) .nil x
  rw [q]
  refine p (Env.pull θ ρ) vs z ⟨by rw [← hv.1,List.length_map],fun i A x a b => ?_⟩ (fun κ X => by rw [Env.pull_get]; exact hc _ _) hz
  have t := hv.2 i (A.ren θ) x (by rw [List.getElem?_map,a]; rfl) b
  rwa [q] at t

theorem size_ren_ge (t : Tm) (ρ : Nat → Nat) (h : ∀ i, i ≤ ρ i) : t.size ≤ (t.ren ρ).size := by
  have up : ∀ (ρ : Nat → Nat), (∀ i, i ≤ ρ i) → ∀ i, i ≤ Tm.upr ρ i := fun ρ h i => by
    cases i with | zero => exact Nat.zero_le _ | succ i => exact Nat.succ_le_succ (h i)
  induction t generalizing ρ with
  | star | box => exact Nat.le_refl _
  | var i => exact Nat.succ_le_succ (h i)
  | app f a p q | cod f a p q => have := p ρ h; have := q ρ h; simp only [Tm.ren,Tm.size]; omega
  | lam f a p q | pi f a p q => have := p ρ h; have := q _ (up ρ h); simp only [Tm.ren,Tm.size]; omega

/-- The main theorem on J: every derivation of `r : C` in the system J becomes a proof, inside the calculus,
    that the instances of r lie in the candidate C; the height is at most (d+1)·kk m, all formulas have size ≤ 6m+1000. -/
theorem adq {d : Nat} {C : Con G .st} (p : J m d G E r C) (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 2*r.size+10 ≤ P) :
    Adq M P ((d+1)*kk m) G E r C := by
  have mo : ∀ {D D' : Nat} {G : List Kind} {E : List (Con G .st)} {r : Tm} {C : Con G .st}, D ≤ D' → Adq M P D G E r C → Adq M P D' G E r C :=
    fun l p _ _ ρ vs z a b c => (p ρ vs z a b c).mono l
  have big : 30*(m*m)+3000 ≤ kk m := (kk_ge l).1
  have ss : ∀ d, (d+1+1)*kk m = (d+1)*kk m+kk m := fun d => Nat.succ_mul _ _
  induction p with
  | star C h => exact fun {_ _} => mo (D:=0+kk m) (by omega) (adq_sort .star (fun _ => rfl) (fun _ r => by cases r) l (by omega))
  | box C h => exact fun {_ _} => mo (D:=0+kk m) (by omega) (adq_sort .box (fun _ => rfl) (fun _ r => by cases r) l (by omega))
  | var h h' => exact fun {_ _} => mo (D:=0+3) (by omega) (adq_var h (by omega))
  | app p q ih ih' =>
    have := p.le; have hP' := hP; simp only [Tm.size] at hP; rw [ss]
    exact fun {_ _} => adq_app l hM hP' p.le (ih (by omega)) (ih' (by omega))
  | lam p q h ih ih' =>
    have hP' := hP; simp only [Tm.size] at hP; rw [ss]
    exact fun {_ _} => adq_lam l hM hP' h p.le (ih (by omega)) (ih' (by omega))
  | pi p q h ih ih' =>
    have hP' := hP; simp only [Tm.size] at hP; rw [ss]
    exact fun {_ _} => adq_pi l hM hP' h (ih (by omega)) (ih' (by omega))
  | cod p q ih ih' =>
    have hP' := hP; simp only [Tm.size] at hP; rw [ss]
    exact fun {_ _} => adq_cod l hM hP' p.le (ih (by omega)) (ih' (by omega))
  | inst D p h h' ih => rw [ss]; exact fun {_ _} => adq_inst l hM (by omega) p.le D h h' (ih hP)
  | gen p h ih => rw [ss]; exact fun {_ _} => adq_gen l hM (by omega) h (ih hP)
  | elall p h ih => rw [ss]; exact fun {_ _} => adq_elall l hM p.le (ih hP)
  | allel p h ih => rw [ss]; exact fun {_ _} => adq_allel l hM (by omega) p.le (ih hP)
  | conv p c ih => rw [ss]; exact fun {_ _} => adq_conv l hM c (ih hP)
  | weak A p ih =>
    rw [ss]; exact fun {_ _} => mo (Nat.le_add_right _ _) (adq_weak (ih (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (size_ren_ge _ _ fun i => Nat.le_succ i)) 10) hP)))
  | ren θ p ih => rw [ss]; exact fun {_ _} => mo (Nat.le_add_right _ _) (adq_ren θ (ih hP))
  | deep p h ih => exact fun {_ _} => mo (Nat.mul_le_mul_right _ (by omega)) (ih hP)
end FiniteTypes
