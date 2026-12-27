-- maxilism | CC BY 4.0
import Judg

/-! Tools for adequacy: codes of substituted terms, values of term variables, neutral inhabitants,
    an object for a given constructor. Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}

theorem Con.q_le (C : Con G κ) : C.q ≤ C.m*C.m := by
  have sq : ∀ x y : Nat, (x+y)*(x+y) = x*x + 2*(x*y) + y*y := by
    intro x y; rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x]; omega
  induction C with
  | var => exact Nat.zero_le _
  | @lam G a b C ih =>
    have := a.w_pos; have w := C.w_le; have := b.w_pos
    simp only [Con.q,Con.m]; rw [sq]
    have : 100 ≤ 100*a.w*(100*a.w) := Nat.le_trans (by omega : 100 ≤ 100*a.w) (Nat.le_mul_of_pos_left _ (by omega))
    omega
  | @app G a b C D p q =>
    have := a.w_pos; have w := C.w_le; have w2 := D.w_le; have := b.w_pos; have o := objc_le a
    simp only [Kind.w] at w
    have h1 : 100*a.w*(100*a.w) ≤ C.m*D.m := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 100*a.w*(100*a.w) = 10000*(a.w*a.w) := by rw [Nat.mul_mul_mul_comm]
    simp only [Con.q,Con.m]; rw [sq,sq]
    omega
  | fn q A B p t =>
    simp only [Con.q,Con.m]; rw [sq,sq]; omega
  | @all G κ C ih =>
    simp only [Con.q,Con.m]; rw [sq,sq]; omega

/-- z is the code of the term r, whose variables have the values vs. -/
def Is (r : Tm) (vs : List (VN g)) (z : VN g) : Numeric g := fun v => v z = code false (r.sub (asg (vs.map v)))
theorem Is_mem {r : Tm} {vs : List (VN g)} {z : VN g} {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) (m : .ar (Is r vs z) ∈ Γ) :
    .ar (Is r (vs.map fun x => σ x) (σ z)) ∈ Θ := by
  have t := e _ m
  have : (Form.ar (Is r vs z)).ren σ = .ar (Is r (vs.map fun x => σ x) (σ z)) := by
    show Form.ar _ = Form.ar _
    congr 1; funext v; simp only [Is,List.map_map]; rfl
  rwa [this] at t
theorem asg_cons (x : Nat) (vs : List Nat) : asg (x::vs) = Tm.push (tm x) (asg vs) := rfl

def capJ : List (VN g) → Cap g
  | [] => .zero
  | x::vs => .join (.var x) (capJ vs)
theorem capJ_depth (vs : List (VN g)) : depth (capJ vs) = 0 := by
  induction vs with | nil => rfl | cons x vs ih => simp only [capJ,depth,ih]; rfl
theorem capJ_ge (vs : List (VN g)) (v : VN g → Nat) : ∀ z ∈ vs.map v, z ≤ (capJ vs).val v := by
  induction vs with
  | nil => intro z h; cases h
  | cons x vs ih =>
    intro z h
    simp only [List.map,List.mem_cons] at h
    simp only [capJ,Cap.val]
    rcases h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih z h) (Nat.le_max_right _ _)
def capM : Nat → Cap g → Cap g
  | 0, r => r
  | k+1, r => .more (capM k r)
theorem capM_depth (k : Nat) (r : Cap g) : depth (capM k r) = k + depth r := by
  induction k with | zero => simp only [capM]; omega | succ k ih => simp only [capM,depth,ih]; omega
theorem capM_val (k : Nat) (r : Cap g) (v : VN g → Nat) : (capM k r).val v = r.val v + k := by
  induction k with | zero => rfl | succ k ih => simp only [capM,Cap.val,ih]; omega

/-- Values of the term variables: members of their types, and terms. -/
def Vals (Γ : Hyps g) (E : List (Con G .st)) (ρ : Env G g) (vs : List (VN g)) : Prop :=
  E.length = vs.length ∧ ∀ (i : Nat) (A : Con G .st) (x : VN g), E[i]? = some A → vs[i]? = some x →
    In A ρ x ∈ Γ ∧ .ar (fun v => ∃ t, v x = code false t) ∈ Γ
theorem Vals.ext {E : List (Con G .st)} {ρ : Env G g} {vs : List (VN g)} (p : Vals Γ E ρ vs) {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) :
    Vals Θ E (ρ.ren σ) (vs.map fun x => σ x) := by
  refine ⟨by rw [List.length_map]; exact p.1,fun i A x a b => ?_⟩
  rw [List.getElem?_map] at b
  obtain ⟨y,b',rfl⟩ := Option.map_eq_some_iff.mp b
  exact ⟨e.in (p.2 i A y a b').1,e _ (p.2 i A y a b').2⟩
theorem Vals.cons {E : List (Con G .st)} {ρ : Env G g} {vs : List (VN g)} (p : Vals Γ E ρ vs) {A : Con G .st} {x : VN g} (m : In A ρ x ∈ Γ)
    (t : .ar (fun v => ∃ t, v x = code false t) ∈ Γ) : Vals Γ (A::E) ρ (x::vs) := by
  refine ⟨congrArg Nat.succ p.1,fun i B y a b => ?_⟩
  cases i with
  | zero => cases a; cases b; exact ⟨m,t⟩
  | succ i => exact p.2 i B y a b
theorem Vals.sub {E : List (Con G .st)} {ρ : Env G g} {vs : List (VN g)} (p : Vals Γ E ρ vs) (i : ∀ b, b ∈ Γ → b ∈ Δ) : Vals Δ E ρ vs :=
  ⟨p.1,fun j A x a b => ⟨i _ (p.2 j A x a b).1,i _ (p.2 j A x a b).2⟩⟩

theorem len_var (i m : Nat) : Len (.var i) m := by
  cases m with | zero => intro u r; cases r | succ m => intro u r; cases r
theorem nt_x0 (b : Bool) (m : Nat) : sys.nt (code b (.var 0)) m := ⟨b,_,rfl,.var 0,len_var 0 m⟩

namespace Prv
variable {c : Form g}
/-- Names the code of a substituted term. -/
theorem numIs (b : Bool) (r : Tm) (vs : List (VN g)) (l : 2*r.size+6 ≤ P)
    (q : Prv M P d (.ar (fun v => v .z = code b (r.sub (asg (vs.map fun x => v (.s x)))))::more n Γ) (c.up n)) : Prv M P (d+1) Γ c := by
  refine .number (.exp (.exp (.exp (capM (2*r.size+3) (capJ vs))))) _ (by simp only [depth,capM_depth,capJ_depth]; omega) (fun v => ⟨code b (r.sub (asg (vs.map v))),?_,rfl⟩) q
  have t := code_sub_le b r (vs.map v) ((capJ vs).val v) (capJ_ge vs v)
  simp only [Cap.val,capM_val]
  exact t
/-- Names variable 0 as a term. -/
theorem numX (l : 6 ≤ P) (q : Prv M P d (.ar (fun v => v .z = code false (.var 0))::more n Γ) (c.up n)) : Prv M P (d+1) Γ c :=
  .number (capM 4 .zero) _ (by rw [capM_depth]; simp only [depth]; omega) (fun v => ⟨code false (.var 0),by simp only [capM_val,Cap.val]; decide,rfl⟩) q
/-- The code of variable 0 belongs to every constructor of kind ∗. -/
theorem inX {C : Con G .st} {ρ : Env G g} (m : CC (cls sys C ρ) ∈ Γ) {x : VN g} (e : .ar (fun v => v x = code false (.var 0)) ∈ Γ) :
    Prv M P (d+10) Γ (In C ρ x) :=
  .i2 (k:=x) m (.arith fun v h => by have a := h _ e; exact (show v x = _ from a) ▸ nt_x0 false _)
/-- Equal numbers have the same types. -/
theorem inEq {C : Con G .st} {ρ : Env G g} {x y : VN g} (u : ∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) → v x = v y) (l : C.m ≤ M)
    (p : Prv M P d Γ (In C ρ x)) : Prv M P (d+3) Γ (In C ρ y) := by
  have e : ∀ w : VN g, (In C (ρ.ren (wk n)) (.z : VN (n::g))).atV w = In C ρ w := fun w => by
    rw [Form.atV,In_ren,Env.ren_ren,show (ρ.ren fun v => plug w (wk n v)) = ρ from Env.ren_id ρ]; rfl
  refine .have' (d:=d+2) (In C ρ x) (Nat.le_trans (sz_In _ _ _) l) (.mono p (by omega)) (.have' (d:=d+1) (eqF x y) (Nat.zero_le _)
    (.arith fun v h => u v fun a m => h a (.tail _ m)) ?_)
  have t := replace (M:=M) (P:=P) (d:=d) (Γ:=eqF x y::In C ρ x::Γ) (In C (ρ.ren (wk n)) .z) x y (.head _) (by rw [e]; exact .tail _ (.head _))
  rwa [e] at t
/-- A type-constructor proof about C may be put into the context. -/
theorem haveCC (C : Con G κ) (ρ : Env G g) (hc : Cands Γ ρ) (l : 3*C.m+200 ≤ M) (l' : 5 ≤ P)
    (q : Prv M P d (CC (cls sys C ρ)::Γ) c) : Prv M P (d+C.m*C.m+1) Γ c := by
  have s := sz_CC (cls sys C ρ) (cls_Le sys _ _); have w := C.w_le
  exact .have' (d:=d+C.m*C.m) _ (by omega) (.mono (cand_con (d:=d) C ρ hc l l') (by have := C.q_le; omega)) (.mono q (by omega))
/-- An object for D, which is a candidate. -/
theorem withOb (D : Con G κ) (ρ : Env G g) (hc : Cands Γ ρ) (l : 3*D.m+200 ≤ M) (l' : 5 ≤ P)
    (q : Prv M P d (Cand sys κ .z::Rep κ .z (cls sys D (ρ.ren (wk κ.lv)))::more κ.lv Γ) (c.up κ.lv)) :
    Prv M P (d+3*(D.m*D.m)+D.m+200) Γ c := by
  have w := D.w_le; have wp := κ.w_pos; have ql := D.q_le; have o := objc_le κ
  have h1 : 100*κ.w*(100*κ.w) ≤ D.m*D.m := Nat.mul_le_mul w w
  have h2 : 100*κ.w*(100*κ.w) = 10000*(κ.w*κ.w) := by rw [Nat.mul_mul_mul_comm]
  have s1 := sz_Rep (.z : V (κ.lv::g) κ.lv) (cls sys D (ρ.ren (wk κ.lv))) _ (cls_Le sys _ _)
  have sl := slot_lv κ
  have ob := Prv.obj (M:=M) (P:=P) (d:=d) (Γ:=Γ) κ (cls sys D ρ) (cls_Le sys _ _) (by omega)
  rw [cls_at] at ob
  refine .mono (.have' (d:=d+2*(D.m*D.m)+D.m+190) _ (by simp only [sz]; omega) (.mono ob (by omega)) (.exE (d:=d+2*(D.m*D.m)+D.m+189) (.head _) ?_)) (by omega)
  let Θ : Hyps (κ.lv::g) := Rep κ .z (cls sys D (ρ.ren (wk κ.lv)))::more κ.lv (.ex κ.lv (Rep κ .z (cls sys D (ρ.ren (wk κ.lv))))::Γ)
  have x : Ext Γ (wk κ.lv) Θ := fun b m => .tail _ (more_mem κ.lv (.tail _ m))
  have s2 := sz_Cand sys (.z : V (κ.lv::g) κ.lv)
  have s3 := sz_CC (cls sys D (ρ.ren (wk κ.lv))) (cls_Le sys _ _)
  refine .mono (.haveCC (d:=d+D.m*D.m+D.m+180) D (ρ.ren (wk κ.lv)) (hc.ext x) l l' ?_) (by omega)
  refine .have' (d:=d+D.m*D.m+D.m+179) (Cand sys κ .z) (by omega) ?_ (.mono (q.thin ?_) (by omega))
  · refine .mono (.have' (d:=d+25*κ.w+88) ((CC (obc (.z : V (κ.lv::g) κ.lv))).iffF (CC (cls sys D (ρ.ren (wk κ.lv))))) (by rw [sz_iff,CC_obc]; omega)
      (.mono (.cCC (d:=d+2*κ.w+3) κ ?_) (by omega)) (.mono (.iff2 (d:=0) (.head _) (.hyp (.tail _ (.head _)))) (by omega))) (by omega)
    intro h σ Ξ r z e
    have m := e.of (.tail _ (.head _)) (Rep_ren _ _ _)
    exact Prv.repE (M:=M) (P:=P) (d:=d) m (Cls.Le.at (cls_Le sys _ _) _) (by omega) r z
  · intro b h
    rcases List.mem_cons.mp h with rfl|h
    · exact .head _
    · rcases List.mem_cons.mp h with rfl|h
      · exact .tail _ (.tail _ (.head _))
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        exact .tail _ (.tail _ (x _ hu))
end Prv
end FiniteTypes
