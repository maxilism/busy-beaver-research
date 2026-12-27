-- maxilism | CC BY 4.0
import Pair

/-! Objects of higher kind inside the calculus. Calculus and proof method: hzyhhzy (Free Return).

    A kind κ₁ → … → κₘ → ∗ denotes sets of tuples (a₁,…,aₘ,z), z a number. `Mem κ F r z` says that
    the object F of level κ.lv contains the tuple (r,z). Tuples are coded one argument at a time with
    `HP`. The only fact used later is comprehension, `Prv.obj`: every class has an object. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g}

/-- Simple kinds. -/
inductive Kind where
  | st
  | ar (a b : Kind)
  deriving DecidableEq
/-- Level of the objects of a kind. -/
def Kind.lv : Kind → Lev
  | .st => pwr n
  | .ar a b => pwr (pl a.lv b.lv)
/-- Number of leaves. -/
def Kind.w : Kind → Nat
  | .st => 1
  | .ar a b => a.w + b.w
theorem Kind.w_pos (κ : Kind) : 1 ≤ κ.w := by induction κ with
  | st => exact Nat.le_refl _
  | ar a b p q => simp only [Kind.w]; omega
theorem slot_lv (κ : Kind) : typeSlot κ.lv = 4 * κ.w := by
  induction κ with
  | st => rfl
  | ar a b p q => have := slot_pl a.lv b.lv; rw [Kind.lv,typeSlot,this,p,q,Kind.w]; omega

/-- Argument tuples: one variable for each argument. -/
inductive Args : Kind → Ctx → Type where
  | nil {g : Ctx} : Args .st g
  | cons {g : Ctx} {a b : Kind} (x : V g a.lv) (r : Args b g) : Args (.ar a b) g
def Args.ren : {κ : Kind} → {g h : Ctx} → Ren g h → Args κ g → Args κ h
  | _, _, _, _, .nil => .nil
  | _, _, _, ρ, .cons x r => .cons (ρ x) (r.ren ρ)
theorem Args.ren_ren {κ : Kind} (r : Args κ g) (ρ : Ren g h) (σ : Ren h l) :
    (r.ren ρ).ren σ = r.ren fun v => σ (ρ v) := by
  induction r generalizing h l with
  | nil => rfl
  | cons x r ih => simp only [Args.ren,ih]
theorem Args.ren_id {κ : Kind} (r : Args κ g) : r.ren (fun v => v) = r := by
  induction r with
  | nil => rfl
  | cons x r ih => simp only [Args.ren,ih]

def Mem : (κ : Kind) → {g : Ctx} → V g κ.lv → Args κ g → V g n → Form g
  | .st, _, X, _, z => .mem X z
  | .ar a b, _, F, .cons x r, z =>
    .ex b.lv (.ex (pl a.lv b.lv) (.conj (.mem (.s (.s F)) .z) (.conj (HP .z (.s (.s x)) (.s .z))
      (Mem b (.s .z) (r.ren fun v => .s (.s v)) (.s (.s z))))))
theorem Mem_ren : (κ : Kind) → {g h : Ctx} → (X : V g κ.lv) → (r : Args κ g) → (z : V g n) → (ρ : Ren g h) →
    (Mem κ X r z).ren ρ = Mem κ (ρ X) (r.ren ρ) (ρ z)
  | .st, _, _, _, _, _, _ => rfl
  | .ar a b, _, _, F, .cons x r, z, ρ => by
    simp only [Mem,Form.ren,HP_ren,Mem_ren b,Args.ren_ren,Args.ren]; rfl
theorem sz_Mem (κ : Kind) {g : Ctx} (X : V g κ.lv) (r : Args κ g) (z : V g n) : sz (Mem κ X r z) ≤ 32 * κ.w + 10 := by
  induction κ generalizing g with
  | st => simp only [Mem,sz,typeSlot]; omega
  | ar a b p q =>
    cases r with | cons x r =>
    have A := sz_HP (.z : V (pl a.lv b.lv::b.lv::g) _) (.s (.s x)) (.s .z)
    have B := q (.s .z : V (pl a.lv b.lv::b.lv::g) _) (r.ren fun v => .s (.s v)) (.s (.s z))
    have := slot_pl a.lv b.lv; have := slot_lv a; have := slot_lv b; have := a.w_pos; have := b.w_pos
    simp only [Mem,sz,Kind.w]; omega

/-! ### Quantifying over all argument tuples -/
/-- ∀ r, φ r. The body is given for every larger context. -/
def AllA : (κ : Kind) → {g : Ctx} → (∀ {h : Ctx}, Ren g h → Args κ h → Form h) → Form g
  | .st, _, φ => φ (fun v => v) .nil
  | .ar a b, _, φ => .all a.lv (AllA b fun σ r => φ (fun v => σ (.s v)) (.cons (σ .z) r))
theorem AllA_ren : (κ : Kind) → {g l : Ctx} → (φ : ∀ {h : Ctx}, Ren g h → Args κ h → Form h) →
    (ψ : ∀ {h : Ctx}, Ren l h → Args κ h → Form h) → (ρ : Ren g l) →
    (∀ {h h' : Ctx} (σ : Ren g h) (τ : Ren h h') (σ' : Ren l h') (r : Args κ h),
      (∀ {i} (v : V g i), σ' (ρ v) = τ (σ v)) → (φ σ r).ren τ = ψ σ' (r.ren τ)) →
    (AllA κ φ).ren ρ = AllA κ ψ
  | .st, _, _, φ, ψ, ρ, e => e (fun v => v) ρ (fun v => v) .nil (fun _ => rfl)
  | .ar a b, _, _, φ, ψ, ρ, e => by
    simp only [AllA]
    refine congrArg (Form.all a.lv) (AllA_ren b _ _ (lift a.lv ρ) ?_)
    intro h h' σ τ σ' r c
    have t := e (fun v => σ (.s v)) τ (fun v => σ' (.s v)) (.cons (σ .z) r) (fun v => c (.s v))
    rw [t]
    simp only [Args.ren]
    rw [← c .z]; rfl
theorem sz_AllA : (κ : Kind) → {g : Ctx} → (φ : ∀ {h : Ctx}, Ren g h → Args κ h → Form h) → (s : Nat) →
    (∀ {h : Ctx} (σ : Ren g h) (r : Args κ h), sz (φ σ r) ≤ s) → sz (AllA κ φ) ≤ s + 7 * κ.w
  | .st, _, φ, s, e => Nat.le_trans (e _ _) (Nat.le_add_right _ _)
  | .ar a b, _, φ, s, e => by
    have t := sz_AllA b (fun σ r => φ (fun v => σ (.s v)) (.cons (σ .z) r)) s (fun σ r => e _ _)
    have := slot_lv a; have := a.w_pos
    simp only [AllA,sz_all,Kind.w]; omega

/-- φ commutes with changes of variables. -/
def Natl {κ : Kind} (φ : ∀ {h : Ctx}, Ren g h → Args κ h → Form h) : Prop :=
  ∀ {h h' : Ctx} (σ : Ren g h) (τ : Ren h h') (r : Args κ h), (φ σ r).ren τ = φ (fun v => τ (σ v)) (r.ren τ)
theorem ren_fun_ext {ρ σ : Ren g h} (e : ∀ {i} (v : V g i), ρ v = σ v) : @ρ = @σ := by
  funext i v; exact e v

namespace Prv
variable {c : Form g}
/-- To prove ∀ r, φ r, prove φ r in every extension of the context. -/
theorem allA {κ : Kind} {φ : ∀ {h : Ctx}, Ren g h → Args κ h → Form h}
    (p : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (r : Args κ h), (∀ b, b ∈ Γ → b.ren σ ∈ Θ) → Prv M P d Θ (φ σ r)) :
    Prv M P (d+2*κ.w) Γ (AllA κ φ) := by
  induction κ generalizing g with
  | st => exact .mono (p (fun v => v) Γ .nil (fun b m => by rwa [Form.ident _ _ (fun _ => rfl)])) (Nat.le_add_right _ _)
  | ar a b _ q =>
    refine .mono (.allI (d:=d+2*b.w) (q ?_)) (by have := a.w_pos; simp only [Kind.w]; omega)
    intro h σ Θ r m
    refine p (fun v => σ (.s v)) Θ (.cons (σ .z) r) ?_
    intro c i
    have t := m _ (more_mem a.lv i)
    rwa [Form.up,ren_ren] at t
theorem useA {κ : Kind} {φ : ∀ {h : Ctx}, Ren g h → Args κ h → Form h} (m : AllA κ φ ∈ Γ) (e : Natl φ) (r : Args κ g)
    (s : ∀ {h : Ctx} (σ : Ren g h) (r : Args κ h), sz (φ σ r) + 7 * κ.w ≤ M) :
    Prv M P (d+2*κ.w) Γ (φ (fun v => v) r) := by
  induction κ generalizing g d with
  | st => cases r; exact .hyp m
  | ar a b _ q =>
    cases r with | cons x r =>
    simp only [Kind.w] at s ⊢
    have wp := a.w_pos; have wq := b.w_pos
    let ψ : ∀ {h : Ctx}, Ren g h → Args b h → Form h := fun σ r => φ σ (.cons (σ x) r)
    have t : (AllA b (g:=a.lv::g) fun σ r => φ (fun v => σ (.s v)) (.cons (σ .z) r)).atV x = AllA b ψ := by
      refine AllA_ren b _ _ _ ?_
      intro h h' σ τ σ' r c
      rw [e]
      have c1 : @(fun {i} (v : V g i) => τ (σ (V.s (j:=a.lv) v))) = @σ' := ren_fun_ext fun v => (c (.s v)).symm
      have c2 : τ (σ (V.z : V (a.lv::g) a.lv)) = σ' x := (c .z).symm
      simp only [Args.ren,ψ]
      rw [c2]
      exact congrArg (fun f : Ren g h' => φ f (.cons (σ' x) (r.ren τ))) c1
    have ss : ∀ {h : Ctx} (σ : Ren g h) (r : Args b h), sz (ψ σ r) + 7 * b.w ≤ M := by
      intro h σ r'; have := s σ (.cons (σ x) r'); simp only [ψ]; omega
    refine .mono (.have' (d:=d+2*b.w+1) (AllA b ψ) ?_ ?_ (.mono (q (d:=d) (φ:=ψ) (.head _) ?_ r ss) (by omega))) (by omega : d+2*b.w+1+1 ≤ _)
    · have := sz_AllA b ψ (M - 7*b.w) (fun σ r => by have := ss σ r; omega)
      have := ss (fun v => v) r; omega
    · rw [← t]; exact .mono (.all (d:=0) m x) (by omega)
    · intro h h' σ τ r'; simp only [ψ]; rw [e]; rfl
end Prv

/-! ### Classes and their objects -/
/-- A class of tuples: a formula for every tuple of variables, natural in the variables. -/
structure Cls (κ : Kind) (g : Ctx) where
  fn : ∀ {h : Ctx}, Ren g h → Args κ h → V h n → Form h
  nat : ∀ {h l : Ctx} (ρ : Ren g h) (σ : Ren h l) (r : Args κ h) (z : V h n),
    (fn ρ r z).ren σ = fn (fun v => σ (ρ v)) (r.ren σ) (σ z)
variable {κ a b : Kind}
/-- Restriction to a larger context. -/
def Cls.at (C : Cls κ g) (ρ : Ren g h) : Cls κ h :=
  ⟨fun σ r z => C.fn (fun v => σ (ρ v)) r z,fun _ τ r z => C.nat _ τ r z⟩
/-- Every instance has size at most s. -/
def Cls.Le (C : Cls κ g) (s : Nat) : Prop := ∀ {h : Ctx} (ρ : Ren g h) (r : Args κ h) (z : V h n), sz (C.fn ρ r z) ≤ s
theorem Cls.Le.at {C : Cls κ g} {s : Nat} (e : C.Le s) (ρ : Ren g h) : (C.at ρ).Le s := fun _ _ _ => e _ _ _

/-- X is an object of the class C. -/
def Rep (κ : Kind) (X : V g κ.lv) (C : Cls κ g) : Form g :=
  AllA κ fun σ r => .all n (.iffF (Mem κ (.s (σ X)) (r.ren (wk n)) .z)
    (C.fn (fun v => .s (σ v)) (r.ren (wk n)) .z))
theorem Rep_nat (X : V g κ.lv) (C : Cls κ g) {l h h' : Ctx} (ρ : Ren g l) (σ : Ren g h) (τ : Ren h h') (σ' : Ren l h') (r : Args κ h)
    (c : ∀ {i} (v : V g i), σ' (ρ v) = τ (σ v)) :
    (Form.all n (.iffF (Mem κ (.s (σ X)) (r.ren (wk n)) .z) (C.fn (fun v => .s (σ v)) (r.ren (wk n)) .z))).ren τ
    = .all n (.iffF (Mem κ (.s (σ' (ρ X))) ((r.ren τ).ren (wk n)) .z)
        ((C.at ρ).fn (fun v => .s (σ' v)) ((r.ren τ).ren (wk n)) .z)) := by
  have e : (r.ren (wk n)).ren (lift n τ) = (r.ren τ).ren (wk n) := by
    rw [Args.ren_ren,Args.ren_ren]; rfl
  have f : @(fun {i} (v : V g i) => V.s (j:=n) (τ (σ v))) = @(fun {i} (v : V g i) => V.s (j:=n) (σ' (ρ v))) :=
    ren_fun_ext fun v => congrArg V.s (c v).symm
  have q : C.fn (fun v => .s (τ (σ v))) ((r.ren τ).ren (wk n)) .z = C.fn (fun v => .s (σ' (ρ v))) ((r.ren τ).ren (wk n)) .z :=
    congrArg (fun f : Ren g (n::h') => C.fn f ((r.ren τ).ren (wk n)) .z) f
  simp only [Form.all,Form.iffF,Form.imp,Form.ren,Mem_ren,C.nat,Cls.at,e,lift]
  rw [q,c X]
theorem Rep_ren (X : V g κ.lv) (C : Cls κ g) (ρ : Ren g h) : (Rep κ X C).ren ρ = Rep κ (ρ X) (C.at ρ) :=
  AllA_ren κ _ _ ρ fun σ τ σ' r c => Rep_nat X C ρ σ τ σ' r c
theorem sz_body {C : Cls κ g} {s : Nat} (e : C.Le s) (X : V (n::h) κ.lv) (ρ : Ren g (n::h)) (r : Args κ (n::h)) :
    sz (Form.all n (.iffF (Mem κ X r .z) (C.fn ρ r .z))) ≤ max (32*κ.w+10) s + 7 := by
  have := sz_Mem κ X r .z
  have := e ρ r .z
  have : typeSlot n = 3 := rfl
  rw [sz_all,sz_iff]; omega
theorem sz_Rep (X : V g κ.lv) (C : Cls κ g) (s : Nat) (e : C.Le s) : sz (Rep κ X C) ≤ max (32*κ.w+10) s + 7 + 7*κ.w := by
  exact sz_AllA κ _ _ fun σ r => sz_body e _ _ _

namespace Prv
variable {c : Form g}
/-- The two directions of `Rep`. -/
theorem repE {X : V g κ.lv} {C : Cls κ g} {s : Nat} (m : Rep κ X C ∈ Γ) (e : C.Le s) (l : max (32*κ.w+10) s + 7 + 7*κ.w ≤ M)
    (r : Args κ g) (z : V g n) : Prv M P (d+2*κ.w+3) Γ (.iffF (Mem κ X r z) (C.fn (fun v => v) r z)) := by
  have w := useA (M:=M) (P:=P) (d:=d) m (fun σ τ r => Rep_nat X C (fun v => v) σ τ (fun v => τ (σ v)) r (fun _ => rfl)) r
    (fun σ r => Nat.le_trans (Nat.add_le_add_right (sz_body e _ _ _) _) l)
  have q : (r.ren (wk n)).ren (plug z) = r := by rw [Args.ren_ren]; exact Args.ren_id r
  have t : (Form.iffF (Mem κ (.s X) (r.ren (wk n)) .z) (C.fn (fun v => .s v) (r.ren (wk n)) .z)).atV z
      = .iffF (Mem κ X r z) (C.fn (fun v => v) r z) := by
    simp only [Form.iffF,Form.imp,Form.atV,Form.ren,Mem_ren,C.nat,q]; rfl
  rw [← t]
  refine .mono (.have' (d:=d+2*κ.w+1) _ ?_ (w.mono (by omega)) (.mono (.all (d:=0) (.head _) z) (by omega))) (by omega)
  exact Nat.le_trans (sz_body e _ _ _) (by omega)
theorem repOut {X : V g κ.lv} {C : Cls κ g} {s : Nat} (m : Rep κ X C ∈ Γ) (e : C.Le s) (l : max (32*κ.w+10) s + 7 + 7*κ.w ≤ M)
    {r : Args κ g} {z : V g n} (p : Prv M P d Γ (Mem κ X r z)) : Prv M P (d+2*κ.w+4) Γ (C.fn (fun v => v) r z) := by
  have := sz_Mem κ X r z; have := e (fun v => v) r z
  refine .have' (d:=d+2*κ.w+3) _ ?_ (repE (d:=d) m e l r z) (.mono (.iff1 (d:=d) (.head _) (p.thin fun _ h => .tail _ h)) (by omega))
  rw [sz_iff]; omega
theorem repIn {X : V g κ.lv} {C : Cls κ g} {s : Nat} (m : Rep κ X C ∈ Γ) (e : C.Le s) (l : max (32*κ.w+10) s + 7 + 7*κ.w ≤ M)
    {r : Args κ g} {z : V g n} (p : Prv M P d Γ (C.fn (fun v => v) r z)) : Prv M P (d+2*κ.w+4) Γ (Mem κ X r z) := by
  have := sz_Mem κ X r z; have := e (fun v => v) r z
  refine .have' (d:=d+2*κ.w+3) _ ?_ (repE (d:=d) m e l r z) (.mono (.iff2 (d:=d) (.head _) (p.thin fun _ h => .tail _ h)) (by omega))
  rw [sz_iff]; omega
/-- To prove that X is an object of C, prove both directions in every extension of the context. -/
theorem repI {X : V g κ.lv} {C : Cls κ g}
    (p : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (r : Args κ h) (z : V h n), (∀ b, b ∈ Γ → b.ren σ ∈ Θ) →
      Mem κ (σ X) r z ∈ Θ → Prv M P d Θ (C.fn σ r z))
    (q : ∀ {h : Ctx} (σ : Ren g h) (Θ : Hyps h) (r : Args κ h) (z : V h n), (∀ b, b ∈ Γ → b.ren σ ∈ Θ) →
      C.fn σ r z ∈ Θ → Prv M P d Θ (Mem κ (σ X) r z)) :
    Prv M P (d+5+2*κ.w) Γ (Rep κ X C) := by
  refine allA (d:=d+5) ?_
  intro h σ Θ r m
  refine .allI (d:=d+3) (.iffI (d:=d) (p (fun v => .s (σ v)) _ _ _ ?_ (.head _)) (q (fun v => .s (σ v)) _ _ _ ?_ (.head _)))
  all_goals
    intro b i
    have t := more_mem n (m b i)
    rw [Form.up,ren_ren] at t
    exact .tail _ t
end Prv
end FiniteTypes
