-- maxilism | CC BY 4.0
import AdqA

/-! Adequacy, one lemma for each rule of J except the rules that change types only.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P m D : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}

/-- Overhead of one rule. -/
def kk (m : Nat) : Nat := 30*(m*m)+3000
theorem kk_ge {m : Nat} (l : 100 ≤ m) : 30*(m*m) + 3000 ≤ kk m ∧ 100*m ≤ m*m := ⟨Nat.le_refl _,Nat.mul_le_mul_right m l⟩
/-- In every context with members of the types E and candidates for G, the instances of r belong to C, by proofs of height D. -/
def Adq (M P D : Nat) (G : List Kind) (E : List (Con G .st)) (r : Tm) (C : Con G .st) : Prop :=
  ∀ {g : Ctx} {Γ : Hyps g} (ρ : Env G g) (vs : List (VN g)) (z : VN g), Vals Γ E ρ vs → Cands Γ ρ → .ar (Is r vs z) ∈ Γ → Prv M P D Γ (In C ρ z)
variable {E : List (Con G .st)} {A B C : Con G .st} {r u t : Tm}

theorem adq_sort (s : Tm) (hs : ∀ σ, s.sub σ = s) (hn : Normal s) (l : 100 ≤ m) (hP : 10 ≤ P) :
    Adq M P (D+kk m) G E s C.el.el := by
  intro g Γ ρ vs z _ _ hz
  have := (kk_ge l).1
  refine .mono (.number (d:=D+2000) .zero (fun v => v .z = 0) (by simp only [depth]; omega) (fun v => ⟨0,Nat.le_refl _,rfl⟩) ?_) (by omega)
  rw [Form.up,In_ren]
  have z1 : ∀ v : VN (n::g) → Nat, (∀ a, Form.ar a ∈ .ar (fun v : VN (n::g) → Nat => v .z = 0)::more n Γ → a v) → v (.s z) = code false s ∧ v .z = 0 := by
    intro v h
    refine ⟨?_,h _ (.head _)⟩
    have := h _ (.tail _ (arMem hz)); rw [Is,hs] at this; exact this
  refine .mono (.fnI (d:=D+1000) (.mono (.snI (d:=0) (m:=.z) fun v h => ?_) (by omega)) ?_) (by omega)
  · obtain ⟨a,b⟩ := z1 v h
    show sys.len (v (.s z)) (v .z)
    rw [a,b]; exact ⟨false,s,rfl,hn⟩
  intro h1 σ Θ a w e _ ha
  have z2 : ∀ v : VN h1 → Nat, (∀ a, Form.ar a ∈ Θ → a v) → v w = code true s ∧ v (σ .z) = 0 := by
    intro v h
    obtain ⟨p,q⟩ := z1 (fun x => v (σ x)) (fun a m => h _ (e _ m))
    refine ⟨?_,q⟩
    obtain ⟨t,x,y⟩ := h _ ha
    have x' : v (σ (.s z)) = code false t := x
    rw [show v (σ (.s z)) = code false s from p] at x'
    obtain ⟨_,rfl⟩ := code_inj x'; exact y
  refine .mono (.fnI (d:=D+900) (.mono (.snI (d:=0) (m:=σ .z) fun v h => ?_) (by omega)) ?_) (by omega)
  · obtain ⟨a,b⟩ := z2 v h
    show sys.len (v w) (v (σ .z))
    rw [a,b]; exact ⟨true,s,rfl,hn⟩
  intro h2 τ Ξ a' w' e' _ ha'
  refine .arithF fun v h => ?_
  obtain ⟨p,_⟩ := z2 (fun x => v (τ x)) (fun a m => h _ (e' _ m))
  obtain ⟨t,x,_⟩ := h _ ha'
  have x' : v (τ w) = code false t := x
  rw [show v (τ w) = code true s from p] at x'
  exact absurd (code_inj x').1 (by decide)

theorem adq_var {i : Nat} (hi : E[i]? = some A) (hA : A.m ≤ M) : Adq M P (D+3) G E (.var i) A := by
  intro g Γ ρ vs z hv _ hz
  have li : i < vs.length := by rw [← hv.1]; exact (List.getElem?_eq_some_iff.mp hi).1
  have hx := List.getElem?_eq_getElem li
  obtain ⟨m1,m2⟩ := hv.2 i A _ hi hx
  have look : ∀ (l : List Nat) (i x : Nat), l[i]? = some x → asg l i = tm x := by
    intro l; induction l with
    | nil => intro i x h; simp at h
    | cons y l ih => intro i x h; cases i with
      | zero => simp at h; rw [h]; rfl
      | succ i => simp at h; exact ih i x (by simpa using h)
  refine .inEq (x:=vs[i]) (fun v h => ?_) hA (.hyp m1)
  obtain ⟨t,e⟩ := h _ m2
  have z1 := h _ hz
  have e2 := look (vs.map v) i (v vs[i]) (by rw [List.getElem?_map,hx]; rfl)
  rw [show v z = _ from z1]
  simp only [Tm.sub]
  rw [e2,show v vs[i] = _ from e,tm_code]

/-- The two parts of a term with two subterms have codes and supply the induction hypotheses. -/
theorem adq_app (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 2*(Tm.app r u).size+10 ≤ P) (hf : (Con.fn false A B).m ≤ m)
    (p : Adq M P D G E r (.fn false A B)) (q : Adq M P D G E u A) : Adq M P (D+kk m) G E (.app r u) B := by
  intro g Γ ρ vs z hv hc hz
  have := (kk_ge l).1
  simp only [Tm.size] at hP
  refine .mono (.numIs (d:=D+102) false r vs (by omega) (.numIs (d:=D+101) false u (vs.map .s) (by omega) ?_)) (by omega)
  let Θ : Hyps (n::n::g) := .ar (fun v => v .z = code false (u.sub (asg ((vs.map .s).map fun x => v (.s x)))))::more n
    (.ar (fun v => v .z = code false (r.sub (asg (vs.map fun x => v (.s x)))))::more n Γ)
  have e : Ext Γ (fun v => .s (.s v)) Θ := Ext.id.more.tail.more.tail
  have p1 := p (Γ:=Θ) (ρ.ren fun v => .s (.s v)) (vs.map fun x => .s (.s x)) (.s .z) (hv.ext e) (hc.ext e) (by
    have t := arMem (k:=n) (List.Mem.head (more n Γ) (a:=Form.ar (fun v => v .z = code false (r.sub (asg (vs.map fun x => v (.s x)))))))
    refine .tail _ (cast (congrArg (fun f => Form.ar f ∈ _) ?_) t)
    funext v; simp only [Is,List.map_map]; rfl)
  have q1 := q (Γ:=Θ) (ρ.ren fun v => .s (.s v)) (vs.map fun x => .s (.s x)) .z (hv.ext e) (hc.ext e) (by
    refine cast (congrArg (fun f => Form.ar f ∈ _) ?_) (List.Mem.head _)
    funext v; simp only [Is,List.map_map]; rfl)
  have s1 := sz_In (.fn false A B) (ρ.ren fun v => (.s (.s v) : V (n::n::g) _)) (.s .z)
  refine .mono (.have' (d:=D+8) _ (by omega) (p1.mono (by omega)) ?_) (by omega)
  rw [show Form.up n (Form.up n (In B ρ z)) = In B (ρ.ren fun v => .s (.s v)) (.s (.s z)) from by rw [Form.up,Form.up,In_ren,In_ren,Env.ren_ren]; rfl]
  refine .fnE (d:=D) (.head _) (q1.thin fun _ h => .tail _ h) (.arith fun v h => ?_)
  have h1 := h _ (.tail _ (.head _))
  have h2 := h _ (.tail _ (.tail _ (arMem (.head _))))
  have h3 := h _ (.tail _ (e _ hz))
  simp only [List.map_map] at h1 h2
  exact ⟨false,_,_,h2,h1,h3⟩

/-! ### Binders -/
/-- The number z is the code of r with tag b, at the values vs. -/
def Ib (b : Bool) (r : Tm) (vs : List (VN g)) (z : VN g) : Numeric g := fun v => v z = code b (r.sub (asg (vs.map v)))
theorem Ib_mem {b : Bool} {r : Tm} {vs : List (VN g)} {z : VN g} {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) (m : .ar (Ib b r vs z) ∈ Γ) :
    .ar (Ib b r (vs.map fun x => σ x) (σ z)) ∈ Θ := by
  have t := e _ m
  have : (Form.ar (Ib b r vs z)).ren σ = .ar (Ib b r (vs.map fun x => σ x) (σ z)) := by
    show Form.ar _ = Form.ar _
    congr 1; funext v; simp only [Ib,List.map_map]; rfl
  rwa [this] at t
namespace Prv
variable {c : Form g} {d : Nat}
/-- `numIs` with a continuation. -/
theorem numIb (b : Bool) (r : Tm) (vs : List (VN g)) (l : 2*r.size+6 ≤ P)
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (z : VN h), Ext Γ σ Θ → .ar (Ib b r (vs.map fun x => σ x) z) ∈ Θ → Prv M P d Θ (c.ren σ)) :
    Prv M P (d+1) Γ c := by
  refine .numIs b r vs l (q (wk n) _ .z Ext.id.more.tail ?_)
  refine cast (congrArg (fun f => Form.ar f ∈ _) ?_) (List.Mem.head _)
  funext v; simp only [Ib,List.map_map]; rfl
theorem snK {z : VN g} (l : 4 ≤ M) (p : Prv M P d Γ (SN z))
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (m : VN h), Ext Γ σ Θ → .ar (fun v => sys.len (v (σ z)) (v m)) ∈ Θ → Prv M P d Θ (c.ren σ)) :
    Prv M P (d+2) Γ c := .snE l p (q (wk n) _ .z Ext.id.more.tail (.head _))
theorem upK (m m' : VN g) (l : 4 ≤ P)
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (k : VN h), Ext Γ σ Θ → .ar (fun v => v k = up2 (v (σ m)) (v (σ m'))) ∈ Θ → Prv M P d Θ (c.ren σ)) :
    Prv M P (d+1) Γ c := .numUp m m' l (q (wk n) _ .z Ext.id.more.tail (.head _))
theorem xK (l : 6 ≤ P)
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (x : VN h), Ext Γ σ Θ → .ar (fun v => v x = code false (.var 0)) ∈ Θ → Prv M P d Θ (c.ren σ)) :
    Prv M P (d+1) Γ c := .numX l (q (wk n) _ .z Ext.id.more.tail (.head _))
/-- The body at a member of the domain. -/
theorem bodyK {B' : Con G .st} (q0 : Adq M P D G (A::E) t B') {ρ : Env G g} {vs : List (VN g)} (hv : Vals Γ E ρ vs) (hc : Cands Γ ρ)
    (l : 2*t.size+6 ≤ P) (hB : B'.m ≤ M) {x : VN g} (hx : In A ρ x ∈ Γ) (ht : .ar (fun v => ∃ t, v x = code false t) ∈ Γ)
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (z : VN h), Ext Γ σ Θ → .ar (Ib false t (σ x::vs.map fun x => σ x) z) ∈ Θ →
      In B' (ρ.ren σ) z ∈ Θ → Prv M P (D+d) Θ (c.ren σ)) : Prv M P (D+d+2) Γ c := by
  refine .numIb (d:=D+d+1) false t (x::vs) l fun σ Θ z e m => ?_
  refine .have' (d:=D+d) (In B' (ρ.ren σ) z) (Nat.le_trans (sz_In _ _ _) hB)
    (.mono (q0 (ρ.ren σ) (σ x::vs.map fun x => σ x) z ((hv.ext e).cons (e.in hx) (e _ ht)) (hc.ext e) m) (by omega)) ?_
  exact q σ _ z e.tail (.tail _ m) (.head _)
/-- Bounds for the annotation and for the body under the binder. -/
theorem openK {B' : Con G .st} (p0 : Adq M P D G E r A.el) (q0 : Adq M P D G (A::E) t B') {ρ : Env G g} {vs : List (VN g)}
    (hv : Vals Γ E ρ vs) (hc : Cands Γ ρ) (l : 2*r.size+2*t.size+6 ≤ P) (hA : A.el.m ≤ M) (hB : B'.m ≤ M)
    (cA : CC (cls sys A ρ) ∈ Γ) (cB : CC (cls sys B' ρ) ∈ Γ)
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (m m' : VN h), Ext Γ σ Θ → .ar (fun v => Len (r.sub (asg ((vs.map fun x => σ x).map v))) (v m)) ∈ Θ →
      .ar (fun v => Len (t.sub (Tm.ups (asg ((vs.map fun x => σ x).map v)))) (v m')) ∈ Θ → Prv M P (D+d) Θ (c.ren σ)) : Prv M P (D+d+40) Γ c := by
  have lA : 4 ≤ M := by simp only [Con.m] at hA; omega
  have sr := size_pos r; have st := size_pos t
  refine .mono (.numIb (d:=D+d+36) false r vs (by omega) fun σ Θ z e m => ?_) (by omega)
  refine .have' (d:=D+d+35) (In A.el (ρ.ren σ) z) (Nat.le_trans (sz_In _ _ _) hA) (.mono (p0 (ρ.ren σ) _ z (hv.ext e) (hc.ext e) m) (by omega)) ?_
  refine .mono (.snK (d:=D+d+31) lA (.mono (.fnSN (d:=0) (.head _)) (by omega)) fun σ2 Θ2 m1 e2 hm1 => ?_) (by omega)
  rw [ren_ren]
  have e3 : Ext Γ (fun v => σ2 (σ v)) Θ2 := Ext.comp e.tail e2
  refine .mono (.xK (d:=D+d+29) (by omega) fun σ4 Θ4 x e4 hx => ?_) (by omega)
  rw [ren_ren]
  have e5 : Ext Γ (fun v => σ4 (σ2 (σ v))) Θ4 := Ext.comp e3 e4
  refine .have' (d:=D+d+28) (In A (ρ.ren fun v => σ4 (σ2 (σ v))) x) (Nat.le_trans (sz_In _ _ _) (by simp only [Con.m] at hA; omega)) (.mono (.inX (d:=0) (clsAt cA e5) hx) (by omega)) ?_
  refine .have' (d:=D+d+27) (.ar fun v => ∃ t, v x = code false t) (Nat.zero_le _) (.arith fun v h => ⟨_,h _ (.tail _ hx)⟩) ?_
  refine .mono (.bodyK (d:=d+20) (E:=E) (A:=A) q0 (hv.ext e5.tail.tail) (hc.ext e5.tail.tail) (by omega) hB (.tail _ (.head _)) (.head _) fun σ6 Θ6 zt e6 ht hB6 => ?_) (by omega)
  rw [ren_ren]
  have e7 : Ext Γ (fun v => σ6 (σ4 (σ2 (σ v)))) Θ6 := Ext.comp e5.tail.tail e6
  refine .mono (.snK (d:=D+d+10) lA (.mono (.i1 (d:=0) (clsAt cB e7) (.hyp (by rwa [Env.ren_ren] at hB6))) (by omega)) fun σ8 Θ8 m2 e8 hm2 => ?_) (by omega)
  rw [ren_ren]
  have e9 : Ext Γ (fun v => σ8 (σ6 (σ4 (σ2 (σ v))))) Θ8 := Ext.comp e7 e8
  have e10 : Ext (.ar (fun v => sys.len (v (σ2 z)) (v m1))::Θ2) (fun v => σ8 (σ6 (σ4 v))) Θ8 := by
    intro b hb
    have hb' : b ∈ Θ2 := by rcases List.mem_cons.mp hb with rfl|hb; exact hm1; exact hb
    exact (Ext.comp (Ext.comp e4.tail.tail e6) e8) b hb'
  refine .have' (d:=D+d+9) (.ar fun v => Len (r.sub (asg ((vs.map fun x => σ8 (σ6 (σ4 (σ2 (σ x))))).map v))) (v (σ8 (σ6 (σ4 m1))))) (Nat.zero_le _) (.arith fun v h => ?_) ?_
  · obtain ⟨b,u,e1,l1⟩ := h _ (e10 _ (.head _))
    have e2 := h _ (Ib_mem e10.cons (Ib_mem (e2.cons) m))
    simp only [List.map_map] at e2
    obtain ⟨_,rfl⟩ := code_inj ((show _ = code b u from e1).symm.trans e2)
    simp only [List.map_map] at l1 ⊢; exact l1
  refine .have' (d:=D+d+8) (.ar fun v => Len (t.sub (Tm.ups (asg ((vs.map fun x => σ8 (σ6 (σ4 (σ2 (σ x))))).map v)))) (v m2)) (Nat.zero_le _) (.arith fun v h => ?_)
    (.mono (q _ _ (σ8 (σ6 (σ4 m1))) m2 e9.tail.tail (.tail _ (.head _)) (.head _)) (by omega))
  obtain ⟨b,u,e1,l1⟩ := h _ (.tail _ hm2)
  have e2 := h _ (.tail _ (Ib_mem e8 ht))
  have e3 := h _ (.tail _ (e8 _ (e6 _ (.tail _ (.tail _ hx)))))
  simp only [List.map_map,List.map_cons] at e2
  obtain ⟨_,rfl⟩ := code_inj ((show _ = code b u from e1).symm.trans e2)
  simp only [List.map_cons,List.map_map] at l1 ⊢
  rw [asg_cons,← Tm.sub_push] at l1
  exact l1.sub_back
end Prv
end FiniteTypes
