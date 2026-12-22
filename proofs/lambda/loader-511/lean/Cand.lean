-- maxilism | CC BY 4.0
import TSub
import Elem

/-! Every constructor denotes a candidate (Girard, Tait), proved in the calculus with explicit heights.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}

/-! ### Extensions of a context -/
/-- Θ contains Γ, moved along σ. -/
def Ext (Γ : Hyps g) (σ : Ren g h) (Θ : Hyps h) : Prop := ∀ b, b ∈ Γ → b.ren σ ∈ Θ
theorem Ext.id : Ext Γ (fun v => v) Γ := fun b m => by rwa [Form.ident _ _ (fun _ => rfl)]
theorem Ext.tail {σ : Ren g h} {Θ : Hyps h} {b : Form h} (e : Ext Γ σ Θ) : Ext Γ σ (b::Θ) := fun c m => .tail _ (e c m)
theorem Ext.more {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) : Ext Γ (fun v => .s (j:=k) (σ v)) (more k Θ) := fun c m => by
  have t := more_mem k (e c m); rwa [Form.up,ren_ren] at t
theorem Ext.comp {σ : Ren g h} {Θ : Hyps h} {τ : Ren h l} {Ξ : Hyps l} (e : Ext Γ σ Θ) (f : Ext Θ τ Ξ) : Ext Γ (fun v => τ (σ v)) Ξ :=
  fun c m => by have t := f _ (e c m); rwa [ren_ren] at t
theorem Ext.of {σ : Ren g h} {Θ : Hyps h} (e : Ext Γ σ Θ) {b : Form g} (m : b ∈ Γ) {c : Form h} (q : b.ren σ = c) : c ∈ Θ := q ▸ e b m
theorem Ext.cons {σ : Ren g h} {Θ : Hyps h} {b : Form g} (e : Ext (b::Γ) σ Θ) : Ext Γ σ Θ := fun c m => e c (.tail _ m)

/-! ### Classes as candidates -/
abbrev CC (C : Cls κ g) : Form g := Cnd sys κ C.fn
theorem CC_ren (C : Cls κ g) (ρ : Ren g h) : (CC C).ren ρ = CC (C.at ρ) :=
  Cnd_ren sys κ _ _ ρ fun σ τ σ' r z c => by
    rw [C.nat]; show C.fn _ _ _ = C.fn _ _ _
    exact congrArg (fun f : Ren g _ => C.fn f (r.ren τ) (τ z)) (ren_fun_ext fun v => (c v).symm)
theorem sz_CC (C : Cls κ g) {s : Nat} (e : C.Le s) : sz (CC C) ≤ max s (32*κ.w+10) + 7*κ.w + 20 := sz_Cnd sys κ _ s fun _ _ _ => e _ _ _
theorem CC_ar (C : Cls (.ar a b) g) : CC C = .all a.lv (.imp (Cand sys a .z) (CC ((C.at (wk a.lv)).app .z))) := rfl
/-- The class of an object. -/
def obc (X : V g κ.lv) : Cls κ g := ⟨fun σ r z => Mem κ (σ X) r z,fun _ _ _ _ => Mem_ren _ _ _ _ _⟩
theorem CC_obc (X : V g κ.lv) : CC (obc X) = Cand sys κ X := rfl
abbrev SN (z : VN g) : Form g := SNf sys z

namespace Prv
variable {c : Form g}
theorem allAt {A : Form (k::g)} {B : Form g} (m : Form.all k A ∈ Γ) (x : V g k) (e : A.atV x = B) : Prv M P (d+1) Γ B := by
  rw [← e]; exact .all m x
theorem andL {A B : Form g} (m : A.conj B ∈ Γ) : Prv M P (d+1) Γ A := .andE m (.hyp (.head _))
theorem andR {A B : Form g} (m : A.conj B ∈ Γ) : Prv M P (d+1) Γ B := .andE m (.hyp (.tail _ (.head _)))
/-- Cut whose size is known from the context. -/
theorem allCut {A : Form (k::g)} {B : Form g} (m : Form.all k A ∈ Γ) (x : V g k) (e : A.atV x = B) (p : Prv M P d (B::Γ) c) : Prv M P (d+2) Γ c :=
  .allE m x (by rw [e]; exact p)

/-- Members of a candidate terminate. -/
theorem c1 {C : Cls .st g} (m : CC C ∈ Γ) {z : VN g} (p : Prv M P d Γ (C.fn (fun v => v) .nil z)) : Prv M P (d+5) Γ (SN z) := by
  change Form.conj _ _ ∈ Γ at m
  refine .andE (d:=d+4) m (.mono (.allCut (d:=d+1) (B:=.imp (C.fn (fun v => v) .nil z) (SN z)) (.head _) z ?_
    (.mp (.head _) (p.thin fun _ h => .tail _ (.tail _ (.tail _ h))))) (by omega))
  simp only [Form.imp,Form.atV,Form.ren,C.nat]; rfl
/-- Neutral terms with a length bound are members. -/
theorem c2 {C : Cls .st g} (m : CC C ∈ Γ) {z k : VN g} (p : Prv M P d Γ (.ar fun v => sys.nt (v z) (v k))) :
    Prv M P (d+10) Γ (C.fn (fun v => v) .nil z) := by
  change Form.conj _ (Form.conj _ _) ∈ Γ at m
  refine .andE (d:=d+9) m (.andE (d:=d+8) (.tail _ (.head _)) (.mono (.allCut (d:=d+3)
    (B:=.all n (.imp (.ar fun v => sys.nt (v (.s z)) (v .z)) (C.fn (fun v => .s v) .nil (.s z)))) (.head _) z ?_
    (.allCut (d:=d+1) (B:=.imp (.ar fun v => sys.nt (v z) (v k)) (C.fn (fun v => v) .nil z)) (.head _) k ?_
    (.mp (.head _) (p.thin fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))))) (by omega)))
  · simp only [Form.all,Form.imp,Form.atV,Form.ren,C.nat]; rfl
  · simp only [Form.imp,Form.atV,Form.ren,C.nat]; rfl
/-- Members are closed under head expansion. -/
theorem c3 {C : Cls .st g} (m : CC C ∈ Γ) {z z' k : VN g} (p : Prv M P d Γ (.ar fun v => sys.hd (v z) (v z') (v k)))
    (q : Prv M P d Γ (C.fn (fun v => v) .nil z')) : Prv M P (d+15) Γ (C.fn (fun v => v) .nil z) := by
  change Form.conj _ (Form.conj _ _) ∈ Γ at m
  refine .andE (d:=d+14) m (.andE (d:=d+13) (.tail _ (.head _)) (.mono (.allCut (d:=d+7)
    (B:=.all n (.all n (.imp (.ar fun v => sys.hd (v (.s (.s z))) (v (.s .z)) (v .z)) (.imp (C.fn (fun v => .s (.s v)) .nil (.s .z)) (C.fn (fun v => .s (.s v)) .nil (.s (.s z)))))))
      (.tail _ (.head _)) z ?_
    (.allCut (d:=d+5) (B:=.all n (.imp (.ar fun v => sys.hd (v (.s z)) (v (.s z')) (v .z)) (.imp (C.fn (fun v => .s v) .nil (.s z')) (C.fn (fun v => .s v) .nil (.s z))))) (.head _) z' ?_
    (.allCut (d:=d+3) (B:=.imp (.ar fun v => sys.hd (v z) (v z') (v k)) (.imp (C.fn (fun v => v) .nil z') (C.fn (fun v => v) .nil z))) (.head _) k ?_
    (.impE (d:=d+1) (.head _) (.mono (p.thin fun _ h => ?_) (by omega)) (.mp (.head _) (q.thin fun _ h => ?_)))))) (by omega)))
  · simp only [Form.all,Form.imp,Form.atV,Form.ren,C.nat]; rfl
  · simp only [Form.all,Form.imp,Form.atV,Form.ren,C.nat]; rfl
  · simp only [Form.imp,Form.atV,Form.ren,C.nat]; rfl
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
/-- To show that a class of numbers is a candidate. -/
theorem mkCC {C : Cls .st g}
    (p1 : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (z : VN h), Ext Γ σ Θ → C.fn σ .nil z ∈ Θ → Prv M P d Θ (SN z))
    (p2 : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (z k : VN h), Ext Γ σ Θ → .ar (fun v => sys.nt (v z) (v k)) ∈ Θ → Prv M P d Θ (C.fn σ .nil z))
    (p3 : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (z z' k : VN h), Ext Γ σ Θ → .ar (fun v => sys.hd (v z) (v z') (v k)) ∈ Θ →
      C.fn σ .nil z' ∈ Θ → Prv M P d Θ (C.fn σ .nil z)) : Prv M P (d+12) Γ (CC C) := by
  have e1 : Ext Γ (wk n) (more n Γ) := Ext.id.more
  have e2 : Ext Γ (fun v => .s (.s v)) (more n (more n Γ)) := e1.more
  have e3 : Ext Γ (fun v => .s (.s (.s v))) (more n (more n (more n Γ))) := e2.more
  refine .andI (d:=d+11) (.mono (.allI (.impI (p1 _ _ _ e1.tail (.head _)))) (by omega)) (.andI (d:=d+10)
    (.mono (.allI (.allI (.impI (p2 _ _ _ .z e2.tail (.head _))))) (by omega))
    (.allI (.allI (.allI (.impI (.impI (p3 _ _ _ _ .z e3.tail.tail (.tail _ (.head _)) (.head _))))))))
/-- A candidate of arrow kind at a candidate. -/
theorem ccAr {C : Cls (.ar a b) g} (m : CC C ∈ Γ) {x : V g a.lv} (p : Prv M P d Γ (Cand sys a x)) : Prv M P (d+3) Γ (CC (C.app x)) := by
  rw [CC_ar] at m
  refine .allCut (d:=d+1) (B:=.imp (Cand sys a x) (CC (C.app x))) m x ?_ (.mp (.head _) (p.thin fun _ h => .tail _ h))
  simp only [Form.imp,Form.atV,Form.ren,CC_ren,Cand_ren]; rfl
/-- Equivalent classes are candidates together. -/
theorem cCC (κ : Kind) {g : Ctx} {Γ : Hyps g} {C D : Cls κ g}
    (p : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (r : Args κ h) (z : VN h), Ext Γ σ Θ → Prv M P d Θ ((C.fn σ r z).iffF (D.fn σ r z))) :
    Prv M P (d+23*κ.w+80) Γ ((CC C).iffF (CC D)) := by
  induction κ generalizing g d with
  | st =>
    have e1 : Ext Γ (wk n) (more n Γ) := Ext.id.more
    have e2 : Ext Γ (fun v => .s (.s v)) (more n (more n Γ)) := e1.more
    have e3 : Ext Γ (fun v => .s (.s (.s v))) (more n (more n (more n Γ))) := e2.more
    refine .mono (.cConj (d:=d+70) (.mono (.cAll (.cImp (d:=d+3) (.mono (p _ _ _ _ e1) (by omega)) (.mono (.iffRefl (d:=0)) (by omega)))) (by omega))
      (.cConj (d:=d+60) (.mono (.cAll (.cAll (.cImp (d:=d+3) (.mono (.iffRefl (d:=0)) (by omega)) (.mono (p _ _ _ _ e2) (by omega))))) (by omega))
      (.cAll (d:=d+50) (.cAll (d:=d+40) (.cAll (d:=d+30) (.mono (.cImp (d:=d+16) (.mono (.iffRefl (d:=0)) (by omega))
        (.mono (.cImp (d:=d) (p _ _ _ _ e3) (p _ _ _ _ e3)) (by omega))) (by omega))))))) (by omega)
  | ar a b _ q =>
    have := a.w_pos
    refine .mono (.cAll (.cImp (d:=d+23*b.w+80) (.mono (.iffRefl (d:=0)) (by omega)) (q (d:=d) (C:=(C.at (wk a.lv)).app .z) (D:=(D.at (wk a.lv)).app .z) ?_))) (by simp only [Kind.w]; omega)
    intro h σ Θ r z e
    exact p _ _ _ _ (Ext.comp (Ext.id.more) e)
end Prv

/-! ### Application: a value of the argument is chosen by comprehension -/
/-- z is in ψ at some object of E. -/
def exC (E : Cls a g) (ψ : Cls (.ar a b) g) : Cls b g :=
  ⟨fun σ r z => .ex a.lv (.conj (Rep a .z ((E.at σ).at (wk a.lv))) (ψ.fn (fun v => .s (σ v)) (.cons .z (r.ren (wk a.lv))) (.s z))),
   fun σ τ r z => by simp only [Form.ren,Rep_ren,ψ.nat,Args.ren,Args.ren_ren]; rfl⟩
/-- ψ is a candidate at every object of E. -/
def allCC (E : Cls a g) (ψ : Cls (.ar a b) g) : Form g :=
  .all a.lv (.imp (Rep a .z (E.at (wk a.lv))) (CC ((ψ.at (wk a.lv)).app .z)))
def hasOb (E : Cls a g) : Form g := .ex a.lv (Rep a .z (E.at (wk a.lv)))
theorem allCC_ren (E : Cls a g) (ψ : Cls (.ar a b) g) (σ : Ren g h) : (allCC E ψ).ren σ = allCC (E.at σ) (ψ.at σ) := by
  simp only [allCC,Form.all,Form.imp,Form.ren,Rep_ren,CC_ren]; rfl
theorem hasOb_ren (E : Cls a g) (σ : Ren g h) : (hasOb E).ren σ = hasOb (E.at σ) := by
  simp only [hasOb,Form.ren,Rep_ren]; rfl
theorem sz_allCC (E : Cls a g) (ψ : Cls (.ar a b) g) (s : Nat) (e : E.Le s) (f : ψ.Le s) : sz (allCC E ψ) ≤ s + 50*(a.w+b.w) + 60 := by
  have p := sz_Rep (.z : V (a.lv::g) a.lv) (E.at (wk a.lv)) s (fun _ _ _ => e _ _ _)
  have q := sz_CC ((ψ.at (wk a.lv)).app (.z : V (a.lv::g) a.lv)) (s:=s) (fun _ _ _ => f _ _ _)
  have := slot_lv a; have := a.w_pos; have := b.w_pos
  simp only [allCC,sz_all,sz_imp]; omega
theorem sz_hasOb (E : Cls a g) (s : Nat) (e : E.Le s) : sz (hasOb E) ≤ s + 50*a.w + 60 := by
  have p := sz_Rep (.z : V (a.lv::g) a.lv) (E.at (wk a.lv)) s (fun _ _ _ => e _ _ _)
  have := slot_lv a; have := a.w_pos
  simp only [hasOb,sz]; omega
/-- ψ with its second argument fixed to the newest variable. -/
def swapC {b1 b2 : Kind} (ψ : Cls (.ar a (.ar b1 b2)) g) : Cls (.ar a b2) (b1.lv::g) :=
  ⟨fun σ r z => match r with | .cons x r => ψ.fn (fun v => σ (.s v)) (.cons x (.cons (σ .z) r)) z,
   fun σ τ r z => by cases r with | cons x r => exact ψ.nat _ _ _ _⟩

namespace Prv
theorem atOb {E : Cls a g} {ψ : Cls (.ar a b) g} (m : allCC E ψ ∈ Γ) {x : V g a.lv} (i : Rep a x E ∈ Γ) : Prv M P (d+3) Γ (CC (ψ.app x)) := by
  refine .allCut (d:=d+1) (B:=.imp (Rep a x E) (CC (ψ.app x))) m x ?_ (.mp (.head _) (.hyp (.tail _ i)))
  simp only [Form.imp,Form.atV,Form.ren,Rep_ren,CC_ren]; rfl
/-- The class of an application is a candidate. -/
theorem exCC (b : Kind) {g : Ctx} {Γ : Hyps g} {E : Cls a g} {ψ : Cls (.ar a b) g} {s : Nat} (e : E.Le s) (f : ψ.Le s)
    (l : s + 50*(a.w+b.w) + 100 ≤ M) (m1 : allCC E ψ ∈ Γ) (m2 : hasOb E ∈ Γ) : Prv M P (d+20*b.w+50) Γ (CC (exC E ψ)) := by
  induction b generalizing g d with
  | st =>
    have wa := a.w_pos
    -- in every extension with an object x of E, ψ at x is a candidate
    have key : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps (a.lv::h)) (c : Form (a.lv::h)), Ext Γ (fun v => .s (σ v)) Θ →
        Rep a .z ((E.at σ).at (wk a.lv)) ∈ Θ → Prv M P (d+30) (CC ((ψ.at (fun v => .s (σ v))).app .z)::Θ) c → Prv M P (d+31) Θ c := by
      intro h σ Θ c x i q
      have z1 := sz_CC ((ψ.at (fun v => V.s (j:=a.lv) (σ v))).app .z) (s:=s) (fun _ _ _ => f _ _ _)
      refine .have' _ ?_ (.mono (atOb (d:=0) (x.of m1 (allCC_ren E ψ _)) i) (by omega)) q
      simp only [Kind.w] at *; omega
    refine .mono (.mkCC (d:=d+40) ?_ ?_ ?_) (by simp only [Kind.w]; omega)
    · intro h σ Θ z x m
      refine .mono (.exE (d:=d+32) m (.andE (d:=d+31) (.head _) (key σ _ _ x.more.tail.tail.tail (.head _) ?_))) (by omega)
      exact .mono (.c1 (d:=0) (.head _) (.hyp (.tail _ (.tail _ (.head _))))) (by omega)
    · intro h σ Θ z k x m
      refine .mono (.exE (d:=d+33) (x.of m2 (hasOb_ren E σ)) (key σ _ _ x.more.tail (.head _) (.exHere (d:=d+29) (.andI (d:=d+28) (.hyp (.tail _ (.head _))) ?_)) |>.mono (by omega))) (by omega)
      exact .mono (.c2 (d:=0) (C:=(ψ.at (fun v => .s (σ v))).app .z) (z:=.s z) (k:=.s k) (.head _) (.hyp (.tail _ (.tail _ (more_mem _ m))))) (by omega)
    · intro h σ Θ z z' k x mh m
      refine .mono (.exE (d:=d+32) m (.andE (d:=d+31) (.head _) (key σ _ _ x.more.tail.tail.tail (.head _) (.exHere (d:=d+29) (.andI (d:=d+28) (.hyp (.tail _ (.head _))) ?_))))) (by omega)
      exact .mono (.c3 (d:=0) (C:=(ψ.at (fun v => .s (σ v))).app .z) (z:=.s z) (z':=.s z') (k:=.s k) (.head _) (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (more_mem _ mh)))))) (.hyp (.tail _ (.tail _ (.head _))))) (by omega)
  | ar b1 b2 _ q =>
    have wa := a.w_pos; have w1 := b1.w_pos; have w2 := b2.w_pos; have t1 := slot_lv b1
    simp only [Kind.w] at l
    refine .mono (.allI (d:=d+20*b2.w+60) (.impI (d:=d+20*b2.w+58) ?_)) (by simp only [Kind.w]; omega)
    let Θ : Hyps (b1.lv::g) := Cand sys b1 .z::more b1.lv Γ
    have x : Ext Γ (wk b1.lv) Θ := Ext.id.more.tail
    have z1 := sz_allCC (E.at (wk b1.lv)) (swapC ψ) s (fun _ _ _ => e _ _ _) (fun σ r z => by cases r; exact f _ _ _)
    have g1 : Prv M P (d+20) Θ (allCC (E.at (wk b1.lv)) (swapC ψ)) := by
      refine .mono (.allI (d:=d+8) (.impI (d:=d+6) ?_)) (by omega)
      have y : Ext Γ (fun v => .s (.s v)) (Rep a .z ((E.at (wk b1.lv)).at (wk a.lv))::more a.lv Θ) := x.more.tail
      have m1' := y.of m1 (allCC_ren E ψ _)
      have z2 := sz_CC ((ψ.at (fun v => V.s (j:=a.lv) (V.s (j:=b1.lv) v))).app (.z : V (a.lv::b1.lv::g) a.lv)) (s:=s) (fun _ _ _ => f _ _ _)
      refine .have' (d:=d+5) _ (by simp only [Kind.w] at z2; omega) (.mono (atOb (d:=0) m1' (x:=.z) (.head _)) (by omega)) ?_
      refine .mono (ccAr (d:=0) (C:=(ψ.at (fun v => V.s (j:=a.lv) (V.s (j:=b1.lv) v))).app .z) (x:=.s .z) (.head _) (.hyp ?_)) (by omega)
      have := more_mem a.lv (Γ:=Θ) (.head _); rw [Form.up,Cand_ren] at this
      exact .tail _ (.tail _ this)
    refine .mono (.have' (d:=d+20*b2.w+55) _ (by omega) (.mono g1 (by omega)) (.mono (q (d:=d) (E:=E.at (wk b1.lv)) (ψ:=swapC ψ) (fun _ _ _ => e _ _ _)
      (fun σ r z => by cases r; exact f _ _ _) (by omega) (.head _) (.tail _ (x.of m2 (hasOb_ren E _)))) (by omega))) (by omega)
end Prv
end FiniteTypes
