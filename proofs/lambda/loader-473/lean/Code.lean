-- maxilism | CC BY 4.0
import Kit

/-! Pairs of objects of different levels, coded inside hzyhhzy's extensional finite-order calculus,
    with the cost of every derivation. Calculus and proof method: hzyhhzy (Free Return).

    `Eqv` is equality at any level, `leib` replaces equals in any formula at constant height,
    `Emb` moves an object to a higher level by singletons, `Pair` is Kuratowski's pair,
    `HP` pairs objects of any two levels. The facts are totality (`*_total`) and injectivity (`*_inj`). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g}

theorem ren_ren (a : Form g) (ρ : Ren g h) (σ : Ren h l) : (a.ren ρ).ren σ = a.ren fun v => σ (ρ v) :=
  Form.comp _ _ _ _ fun _ => rfl
theorem ren_ext (a : Form g) (ρ σ : Ren g h) (e : ∀ {i} (v : V g i), ρ v = σ v) : a.ren ρ = a.ren σ := by
  have := Form.comp a (fun v => v) ρ σ e
  rwa [Form.ident a (fun v => v) (fun _ => rfl)] at this

/-- Two renamings of the same formula agree when they agree on variables. -/
theorem ren_two {h' : Ctx} (a : Form g) (ρ : Ren g h) (σ : Ren h l) (ρ' : Ren g h') (σ' : Ren h' l)
    (e : ∀ {i} (v : V g i), σ (ρ v) = σ' (ρ' v)) : (a.ren ρ).ren σ = (a.ren ρ').ren σ' := by
  rw [ren_ren,ren_ren]; exact ren_ext _ _ _ e

/-! ### Sets given by a formula -/
def IsSet (S : V g (pwr k)) (a : Form (k::g)) : Form g := .all k (.iffF (.mem (.s S) .z) a)
theorem IsSet_ren (S : V g (pwr k)) (a : Form (k::g)) (ρ : Ren g h) :
    (IsSet S a).ren ρ = IsSet (ρ S) (a.ren (lift k ρ)) := rfl
theorem IsSet_up (S : V g (pwr k)) (a : Form (k::g)) :
    (IsSet S a).up j = IsSet (.s S) (a.ren (lift k (wk j))) := rfl
theorem sz_IsSet (S : V g (pwr k)) (a : Form (k::g)) : sz (IsSet S a) = max (typeSlot k) (sz a) + 7 := by
  simp only [IsSet,sz_all,sz_iff,sz]; omega

theorem lift_at (a : Form (k::g)) (x : V g k) : (a.ren (lift k (wk j))).atV (.s x) = (a.atV x).up j := by
  unfold Form.atV Form.up
  exact ren_two _ _ _ _ _ (by intro i v; cases v <;> rfl)

namespace Prv
variable {a b c : Form g}
/-- Comprehension, with the set in the form `IsSet`. -/
theorem comp (a : Form (k::g)) (l : max (typeSlot k) (sz a) + 7 ≤ M)
    (p : Prv M P d (IsSet .z (a.ren (lift k (wk (pwr k))))::more (pwr k) Γ) (c.up (pwr k))) :
    Prv M P (d+1) Γ c := collectI a l p
theorem setE {S : V g (pwr k)} {a : Form (k::g)} (i : IsSet S a ∈ Γ) (x : V g k)
    (p : Prv M P d Γ (.mem S x)) : Prv M P (d+4) Γ (a.atV x) :=
  .allE i x (.iff1 (a:=.mem S x) (b:=a.atV x) (.head _) (p.thin fun _ h => .tail _ h))
theorem setI {S : V g (pwr k)} {a : Form (k::g)} (i : IsSet S a ∈ Γ) (x : V g k)
    (p : Prv M P d Γ (a.atV x)) : Prv M P (d+4) Γ (.mem S x) :=
  .allE i x (.iff2 (a:=.mem S x) (b:=a.atV x) (.head _) (p.thin fun _ h => .tail _ h))
/-- The newest variable is a witness for an older existential statement. -/
theorem exHere {Γ : Hyps (k::g)} {b : Form (k::g)} (p : Prv M P d Γ b) : Prv M P (d+1) Γ ((Form.ex k b).up k) :=
  .exI .z (cast (congrArg (Prv M P d Γ) (again b).symm) p)
/-- A set given by a formula is a witness. -/
theorem exSet (a : Form (k::g)) {b : Form (pwr k::g)} (l : max (typeSlot k) (sz a) + 7 ≤ M)
    (p : Prv M P d (IsSet .z (a.ren (lift k (wk (pwr k))))::more (pwr k) Γ) b) :
    Prv M P (d+2) Γ (.ex (pwr k) b) := .comp a l (.exHere p)
end Prv

/-! ### Equality at every level -/
def Eqv : {k : Lev} → V g k → V g k → Form g
  | n, x, y => eqF x y
  | pwr _, x, y => same x y
theorem Eqv_ren (x y : V g k) (ρ : Ren g h) : (Eqv x y).ren ρ = Eqv (ρ x) (ρ y) := by cases k <;> rfl
@[simp] theorem Eqv_up (x y : V g k) : (Eqv x y).up j = Eqv (.s x) (.s y) := Eqv_ren _ _ _
@[simp] theorem Eqv_atV (x y : V (j::g) k) (z : V g j) : (Eqv x y).atV z = Eqv (plug z x) (plug z y) := Eqv_ren _ _ _
theorem sz_Eqv (x y : V g k) : sz (Eqv x y) ≤ typeSlot k + 6 := by
  cases k with
  | n => exact Nat.zero_le _
  | pwr k => rw [Eqv,sz_same]; simp only [typeSlot]; omega

namespace Prv
theorem refl (x : V g k) : Prv M P (d+5) Γ (Eqv x x) := by
  cases k with
  | n => exact .arith fun _ _ => rfl
  | pwr k => exact .allI (.iffI (.hyp (.head _)) (.hyp (.head _)))

/-- Leibniz: an equal object may replace x in any formula, at constant height. -/
theorem leib (a : Form (k::g)) {x y : V g k} (l : max (typeSlot k) (sz a) + 7 ≤ M)
    (i : Eqv x y ∈ Γ) (p : Prv M P d Γ (a.atV x)) : Prv M P (d+15) Γ (a.atV y) := by
  refine .have' (d:=d+14) (a.atV x) (by rw [sz_atV]; omega) (p.mono (by omega)) ?_
  cases k with
  | n => exact .mono (.replace (d:=0) a x y (.tail _ i) (.head _)) (by omega)
  | pwr k =>
    refine .comp (d:=d+13) a l ?_
    rw [← lift_at]
    refine .mono (.setE (.head _) (.s y) (.have' (d:=6) (.mem .z (.s x)) (by simp only [sz]; omega) ?_ (.extI (x:=.s x) (y:=.s y) .z ?_ (.head _)))) (by omega)
    · refine .mono (.setI (d:=0) (.head _) (.s x) ?_) (by omega)
      rw [lift_at]; exact .hyp (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (more_mem (pwr (pwr k)) i)))

theorem symm {x y : V g k} (l : typeSlot k + 13 ≤ M) (i : Eqv x y ∈ Γ) : Prv M P (d+20) Γ (Eqv y x) := by
  have := sz_Eqv (.z : V (k::g) k) (.s x)
  have e : (Eqv (.z : V (k::g) k) (.s x)).atV y = Eqv y x := Eqv_atV _ _ _
  rw [← e]
  exact .leib _ (by omega) i (by rw [Eqv_atV]; exact .refl x)
theorem trans {x y z : V g k} (l : typeSlot k + 13 ≤ M) (i : Eqv x y ∈ Γ) (j : Eqv y z ∈ Γ) :
    Prv M P (d+15) Γ (Eqv x z) := by
  have := sz_Eqv (.s x : V (k::g) k) .z
  have e : (Eqv (.s x : V (k::g) k) .z).atV z = Eqv x z := Eqv_atV _ _ _
  rw [← e]
  exact .leib _ (by omega) j (by rw [Eqv_atV]; exact .hyp i)
end Prv

/-! ### Moving an object to a higher level -/
inductive Le : Lev → Lev → Type where
  | refl (i : Lev) : Le i i
  | up {i k : Lev} : Le i k → Le i (pwr k)

/-- y is x, moved up by singletons. -/
def Emb : {i k : Lev} → Le i k → {g : Ctx} → V g k → V g i → Form g
  | _, _, .refl _, _, y, x => Eqv y x
  | _, _, .up l, _, y, x => IsSet y (Emb l .z (.s x))
theorem Emb_refl (y x : V g i) : Emb (.refl i) y x = Eqv y x := by rw [Emb]
theorem Emb_step (e : Le i k) (y : V g (pwr k)) (x : V g i) : Emb e.up y x = IsSet y (Emb e .z (.s x)) := by rw [Emb]
theorem Emb_ren (e : Le i k) (y : V g k) (x : V g i) (ρ : Ren g h) : (Emb e y x).ren ρ = Emb e (ρ y) (ρ x) := by
  induction e generalizing g h with
  | refl => rw [Emb_refl,Emb_refl]; exact Eqv_ren _ _ _
  | up e ih => rw [Emb_step,Emb_step,IsSet_ren,ih]; rfl
@[simp] theorem Emb_up (e : Le i k) (y : V g k) (x : V g i) : (Emb e y x).up j = Emb e (.s y) (.s x) := Emb_ren _ _ _ _
@[simp] theorem Emb_atV (e : Le i k) (y : V (j::g) k) (x : V (j::g) i) (z : V g j) :
    (Emb e y x).atV z = Emb e (plug z y) (plug z x) := Emb_ren _ _ _ _
theorem sz_Emb (e : Le i k) (y : V g k) (x : V g i) : sz (Emb e y x) ≤ 7 * typeSlot k := by
  induction e generalizing g with
  | refl => have := sz_Eqv y x; have := typeSlot_pos i; rw [Emb_refl]; omega
  | up e ih => have := ih .z (.s x); rw [Emb_step,sz_IsSet]; simp only [typeSlot]; omega

namespace Prv
variable {c : Form g}
theorem emb_total (e : Le i k) (x : V g i) (l : 7 * typeSlot k + 14 ≤ M) : Prv M P (d+7) Γ (.ex k (Emb e .z (.s x))) := by
  cases e with
  | refl => exact .mono (.exI (d:=d+5) x (by rw [Emb_atV,Emb_refl]; exact .refl x)) (by omega)
  | @up k e =>
    have := sz_Emb e (.z : V (k::g) k) (.s x)
    simp only [typeSlot] at l
    refine .mono (.exSet (d:=d) (Emb e .z (.s x)) (by omega) (.hyp ?_)) (by omega)
    rw [Emb_step,Emb_ren]; exact .head _
theorem emb_inj (e : Le i k) {y : V g k} {x x' : V g i} (l : 7 * typeSlot k + 14 ≤ M)
    (p : Emb e y x ∈ Γ) (q : Emb e y x' ∈ Γ) : Prv M P (d + 12*typeSlot k) Γ (Eqv x x') := by
  induction e generalizing g d with
  | refl =>
    have := typeSlot_pos i
    rw [Emb_refl] at p q
    refine .mono (.have' (d:=d+20) (Eqv x y) (by have := sz_Eqv x y; omega) (.symm (by omega) p) ?_) (by omega)
    exact .mono (.trans (d:=d+5) (by omega) (.head _) (.tail _ q)) (by omega)
  | @up k e ih =>
    have t := typeSlot_pos k
    simp only [typeSlot] at l ⊢
    -- some w at the lower level codes x; it lies in y, so it codes x' as well
    refine .mono (.have' (d:=d+12*typeSlot k+8) (.ex k (Emb e .z (.s x))) ?_ ?_ (.exE (.head _) ?_)) (by omega : d+12*typeSlot k+8+1 ≤ _)
    · have := sz_Emb e (.z : V (k::g) k) (.s x); simp only [sz]; omega
    · exact .mono (.emb_total (d:=d) e x (by omega)) (by omega)
    rw [Eqv_up]
    have p' := more_mem k p
    have q' := more_mem k q
    rw [Emb_step,IsSet_up,Emb_ren] at p' q'
    refine .mono (.have' (d:=d+12*typeSlot k+1) (.mem (.s y) .z) (by simp only [sz]; omega)
      (.mono (.setI (d:=0) (.tail _ (.tail _ p')) .z (by rw [Emb_atV]; exact .hyp (.head _))) (by omega)) ?_) (by omega)
    refine .mono (.have' (d:=d+12*typeSlot k) (Emb e .z (.s x')) (by have := sz_Emb e (.z : V (k::g) k) (.s x'); omega) ?_ ?_) (by omega)
    · have r := Prv.setE (M:=M) (P:=P) (d:=0) (.tail (Form.mem (.s y) .z) (.tail (Emb e .z (.s x)) (.tail (Form.up k (.ex k (Emb e .z (.s x)))) q'))) .z (.hyp (.head _))
      rw [Emb_atV] at r
      exact r.mono (by omega)
    · exact ih (by omega) (.tail _ (.tail _ (.head _))) (.head _)
end Prv
end FiniteTypes
