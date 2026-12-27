-- maxilism | CC BY 4.0 for original contributions
import EOne
import BFrame
import HighFree

/- A template body consumes an environment. Eliminate a parameter by
   choosing the first argument at which the remaining action can fire. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h l : Ctx} {t i j : Lev} {M P d K : Nat}

def View.permit (S : View t g) : {i : Lev} → V g i → Form g
  | n, _ => .ar fun _ => True
  | pwr i, x => if h : typeSlot (pwr i) ≤ typeSlot t then
      Form.ex (cell t) ((tag (toLevel _ _ h) .z (.s x)).conj ((S.ren (wk (cell t))).has .z))
    else .ar fun _ => True

def View.lex (S : View t g) (x y : V g (cell t)) :=
  (S.has y).conj ((lt S.base x y).or (Eqv x y))

def View.cmp (S : View t g) : {i : Lev} → V g i → V g i → Form g
  | n, x, y => leN x y
  | pwr i, x, y => if h : typeSlot (pwr i) ≤ typeSlot t then
      let u := toLevel _ _ h
      Form.ex (cell t) (.ex (cell t) ((tag u (.s .z) (.s (.s x))).conj
        ((tag u .z (.s (.s y))).conj (((S.ren (wk (cell t))).ren (wk (cell t))).lex (.s .z) .z))))
    else .ar fun _ => False

theorem View.lexRen (S : View t g) (x y : V g (cell t)) (ρ : Ren g h) :
    (S.lex x y).ren ρ = (S.ren ρ).lex (ρ x) (ρ y) := by
  simp only [View.lex,Form.or,Form.ren,ltRen,Eqv_ren,View.hasRen]; rfl

theorem View.permitRen (S : View t g) (x : V g i) (ρ : Ren g h) :
    (S.permit x).ren ρ = (S.ren ρ).permit (ρ x) := by
  cases i with
  | n => rfl
  | pwr i => simp only [View.permit]; split <;> simp only [Form.ren,tagRen,View.hasRen,View.renRen] <;> rfl

theorem View.cmpRen (S : View t g) (x y : V g i) (ρ : Ren g h) :
    (S.cmp x y).ren ρ = (S.ren ρ).cmp (ρ x) (ρ y) := by
  cases i with
  | n => rfl
  | pwr i => simp only [View.cmp]; split <;> simp only [Form.ren,tagRen,View.lexRen,View.renRen] <;> rfl

theorem View.permitSize (S : View t g) (x : V g i) : sz (S.permit x) ≤ 7*typeSlot t+180 := by
  cases i with
  | n => exact Nat.zero_le _
  | pwr i =>
    simp only [View.permit]; split
    · rename_i h
      have := tagSize (toLevel _ _ h) (.z : V (cell t::g) (cell t)) (.s x)
      have := (S.ren (wk (cell t))).hasSize .z
      simp only [sz,cell,typeSlot] at *; omega
    · exact Nat.zero_le _

theorem View.lexSize (S : View t g) (x y : V g (cell t)) : sz (S.lex x y) ≤ typeSlot t+160 := by
  have := S.hasSize y; have := ltSize S.base x y; have := sz_Eqv x y
  simp only [View.lex,sz,sz_or,cell,typeSlot] at *; omega

theorem View.cmpSize (S : View t g) (x y : V g i) : sz (S.cmp x y) ≤ 7*typeSlot t+180 := by
  cases i with
  | n => exact Nat.zero_le _
  | pwr i =>
    simp only [View.cmp]; split
    · rename_i h
      have := tagSize (toLevel _ _ h) (.s .z : V (cell t::cell t::g) (cell t)) (.s (.s x))
      have := tagSize (toLevel _ _ h) (.z : V (cell t::cell t::g) (cell t)) (.s (.s y))
      have := ((S.ren (wk (cell t))).ren (wk (cell t))).lexSize (.s .z) .z
      simp only [sz,cell,typeSlot] at *; omega
    · exact Nat.zero_le _

structure Prog (t : Lev) (g : Ctx) where
  run : ∀ {h : Ctx}, View t h → Ren g h → V h (cell t) → Form h
  ren : ∀ {h l : Ctx} (S : View t h) (ρ : Ren g h) (x : V h (cell t)) (σ : Ren h l),
    (run S ρ x).ren σ = run (S.ren σ) (thenR ρ σ) (σ x)
  size : Nat
  bound : ∀ {h : Ctx} (S : View t h) (ρ : Ren g h) (x : V h (cell t)), sz (run S ρ x) ≤ size

structure Sound (F : Prog t g) (K M P d : Nat) : Prop where
  unique : ∀ {h : Ctx} {Γ : Hyps h} {S : View t h} {ρ : Ren g h} {x y : V h (cell t)},
    lin S.base ∈ Γ → F.run S ρ x ∈ Γ → F.run S ρ y ∈ Γ → RPrv M P d Γ (Eqv x y)
  stable : ∀ {h : Ctx} {Γ : Hyps h} {S T : View t h} (ρ : Ren g h) (x : V h (cell t)),
    lin S.base ∈ Γ → lin T.base ∈ Γ → works S T ∈ Γ → RPrv M P d Γ ((F.run S ρ x).iffF (F.run T ρ x))
  new : ∀ {h : Ctx} {Γ : Hyps h} {S : View t h} {ρ : Ren g h} {x : V h (cell t)},
    lin S.base ∈ Γ → F.run S ρ x ∈ Γ → RPrv M P d Γ (S.has x).neg
  safe : ∀ {h : Ctx} {Γ : Hyps h} {B : V h (book (cell t))} {i : Lev} (u : Le (pwr (pwr i)) t)
    (v : Le (pwr i) t) {ρ : Ren g h} {x : V h (pwr (pwr i))} {y : V h (pwr i)} {z : V h (cell t)},
    typeSlot (pwr (pwr i)) ≤ K → lin B ∈ Γ → F.run (before B z) ρ z ∈ Γ → tag u z x ∈ Γ →
    Form.mem x y ∈ Γ → RPrv M P d Γ (earlier v B z y)

end FiniteTypes.Birth
