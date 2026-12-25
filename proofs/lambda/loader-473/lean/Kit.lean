-- maxilism | CC BY 4.0
import KSize
import KHier

/-! Natural deduction on top of hzyhhzy's extensional finite-order calculus, with measures.

    `Prv M P d Γ a`: Γ proves a. d bounds the height, P the depth of numerical bounds, and ONE
    number M bounds the size of every formula and level, so width conditions are needed only
    where a new formula enters (`have'`, `collectI`, ...). The width of the tree is 4M+10. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h : Ctx} {i k : Lev} {M P d d' : Nat} {Γ Δ : Hyps g}

/-- One size for formulas: it bounds connective depth, slots and (four times) the rank. -/
def sz : {g : Ctx} → Form g → Nat
  | _, .ar _ => 0
  | _, .mem (i:=i) _ _ => typeSlot i
  | _, .neg a => sz a + 1
  | _, .conj a b => max (sz a) (sz b) + 1
  | _, .ex k a => max (typeSlot k) (sz a) + 1

@[simp] theorem sz_ren (a : Form g) (ρ : Ren g h) : sz (a.ren ρ) = sz a := by
  induction a generalizing h with
  | ar => rfl
  | mem => rfl
  | neg _ ih => simp only [Form.ren,sz,ih]
  | conj _ _ p q => simp only [Form.ren,sz,p,q]
  | ex _ _ ih => simp only [Form.ren,sz,ih]
@[simp] theorem sz_up (a : Form g) : sz (a.up k) = sz a := sz_ren _ _
@[simp] theorem sz_atV (a : Form (k::g)) (x : V g k) : sz (a.atV x) = sz a := sz_ren _ _

theorem dep_sz (a : Form g) : dep a ≤ sz a := by
  induction a with
  | ar => exact Nat.le_refl _
  | mem => exact Nat.zero_le _
  | neg _ ih => simp only [dep,sz]; omega
  | conj _ _ p q => simp only [dep,sz]; omega
  | ex _ _ ih => simp only [dep,sz]; omega
theorem slots_sz (a : Form g) : slots a ≤ sz a := by
  induction a with
  | ar => exact Nat.le_refl _
  | mem => exact Nat.le_refl _
  | neg _ ih => simp only [slots,sz]; omega
  | conj _ _ p q => simp only [slots,sz]; omega
  | ex _ _ ih => simp only [slots,sz]; omega
theorem rank_sz (a : Form g) : rank (tr a) ≤ 4 * sz a := by
  induction a with
  | ar => exact Nat.zero_le _
  | @mem g i x u =>
    have := rkb_slot i
    simp only [tr,rank_belongs,sz]; omega
  | neg _ ih => simp only [tr,rank,sz]; omega
  | conj _ _ p q => simp only [tr,rank,sz]; omega
  | ex _ _ ih => simp only [tr,rank,sz]; omega

/-- The context and all its formulas are below M. -/
structure Small (M : Nat) (Γ : Hyps g) : Prop where
  three : 3 ≤ M
  ctx : high g ≤ M
  all : ∀ b ∈ Γ, sz b ≤ M

def wid (M : Nat) := 4*M+10
theorem Small.fit (s : Small M Γ) {a : Form g} (l : sz a ≤ M) : Fit (wid M) (tr a) := by
  have := rank_sz a; have := s.ctx; unfold wid; constructor <;> omega
theorem Small.cons (s : Small M Γ) {a : Form g} (l : sz a ≤ M) : Small M (a::Γ) :=
  ⟨s.three,s.ctx,fun b h => by rcases List.mem_cons.mp h with rfl|h; exact l; exact s.all b h⟩
theorem Small.up (s : Small M Γ) (l : typeSlot k ≤ M) : Small M (more k Γ) := by
  refine ⟨s.three,by have := s.ctx; simp only [high]; omega,fun b h => ?_⟩
  obtain ⟨c,h',rfl⟩ := List.mem_map.mp h
  rw [sz_up]; exact s.all c h'
theorem Small.sub (s : Small M Γ) (i : ∀ a, a ∈ Δ → a ∈ Γ) : Small M Δ :=
  ⟨s.three,s.ctx,fun b h => s.all b (i b h)⟩
theorem slot_le_high (x : V g k) (s : high g ≤ M) : typeSlot k ≤ M := Nat.le_trans (high_var x) s

def Prv (M P d : Nat) {g : Ctx} (Γ : Hyps g) (a : Form g) : Prop :=
  Small M Γ → sz a ≤ M → Tree (wid M) P d (a.neg::Γ)

def Form.or (a b : Form g) : Form g := .neg (.conj (.neg a) (.neg b))

theorem sz_imp (a b : Form g) : sz (a.imp b) = max (sz a) (sz b + 1) + 2 := by simp only [Form.imp,sz]
theorem sz_all (a : Form (k::g)) : sz (Form.all k a) = max (typeSlot k) (sz a + 1) + 2 := by simp only [Form.all,sz]
theorem sz_or (a b : Form g) : sz (a.or b) = max (sz a) (sz b) + 3 := by simp only [Form.or,sz]; omega
theorem sz_iff (a b : Form g) : sz (a.iffF b) = max (sz a) (sz b) + 4 := by simp only [Form.iffF,Form.imp,sz]; omega
theorem sz_setDef (a : Form (k::g)) : sz (setDef a) = max (typeSlot k) (sz a) + 7 := by
  simp only [setDef,sz_all,sz_iff,sz_ren,sz]; omega
theorem sz_same (x y : V g (pwr k)) : sz (same x y) = typeSlot k + 7 := by
  simp only [same,sz_all,sz_iff,sz]; omega

/-- Discharges membership in an explicit context, also under `more`. -/
syntax "inn" : tactic
macro_rules
  | `(tactic| inn) => `(tactic| first | assumption | exact List.mem_cons_self | (apply List.mem_cons_of_mem; inn))

namespace Prv
variable {a b c : Form g}

theorem mono (p : Prv M P d Γ a) (l : d ≤ d') : Prv M P d' Γ a :=
  fun s z => (p s z).taller l
theorem thin (p : Prv M P d Δ a) (i : ∀ b, b ∈ Δ → b ∈ Γ) : Prv M P d Γ a :=
  fun s z => (p (s.sub i) z).thin (Nat.le_refl _) (by
    intro b h; rcases List.mem_cons.mp h with rfl|h
    · exact .head _
    · exact .tail _ (i b h))
theorem wider {M P' : Nat} (p : Prv M P d Γ a) (l : P ≤ P') : Prv M P' d Γ a :=
  fun s z => (p s z).wider (Nat.le_refl _) l
/-- Swap the context for one that contains it. -/
private theorem th {K : Nat} {Γ Δ : Hyps g} (p : Tree K P d Δ) (i : ∀ a, a ∈ Δ → a ∈ Γ) : Tree K P d Γ :=
  p.thin (Nat.le_refl _) i
private theorem zeroTree {K : Nat} {Γ : Hyps g} (p : Tree K P 0 Γ) : Tree K P d Γ := p.taller (Nat.zero_le _)

/-! ### Structural and propositional rules -/
theorem hyp (i : a ∈ Γ) : Prv M P d Γ a :=
  fun _ _ => zeroTree (.clash a (.tail _ i) (.head _))
/-- New formula: its size must be below M. -/
theorem have' (c : Form g) (l : sz c ≤ M) (p : Prv M P d Γ c) (q : Prv M P d (c::Γ) a) : Prv M P (d+1) Γ a := by
  intro s z
  refine .cut c (s.fit l) (th (q (s.cons l) z) ?_) (th (p s l) ?_)
  · intro b h; simp only [List.mem_cons] at *; grind only
  · intro b h; simp only [List.mem_cons] at *; grind only
/-- Classical reasoning costs nothing. -/
theorem contra (p : Prv M P d (a.neg::Γ) a) (l : sz a + 1 ≤ M) : Prv M P d Γ a := by
  intro s z
  exact th (p (s.cons (by simpa only [sz] using l)) z) (by intro b h; simp only [List.mem_cons] at *; grind only)
theorem negE (i : a.neg ∈ Γ) (p : Prv M P d Γ a) : Prv M P d Γ c := by
  intro s z
  have l := s.all _ i; simp only [sz] at l
  exact th (p s (by omega)) (by intro b h; simp only [List.mem_cons] at *; grind only)
theorem negI (p : Prv M P d (a::Γ) a.neg) : Prv M P (d+1) Γ a.neg := by
  intro s z
  have l : sz a ≤ M := by simp only [sz] at z; omega
  exact .dn (a:=a) (s.fit l) (.head _) (th (p (s.cons l) z) (by intro b h; simp only [List.mem_cons] at *; grind only))
theorem andI (p : Prv M P d Γ a) (q : Prv M P d Γ b) : Prv M P (d+1) Γ (a.conj b) := by
  intro s z
  simp only [sz] at z
  exact .branch (a:=a) (b:=b) (s.fit (by omega)) (s.fit (by omega)) (.head _)
    (th (p s (by omega)) (by intro b h; simp only [List.mem_cons] at *; grind only))
    (th (q s (by omega)) (by intro b h; simp only [List.mem_cons] at *; grind only))
theorem andE (i : a.conj b ∈ Γ) (p : Prv M P d (a::b::Γ) c) : Prv M P (d+1) Γ c := by
  intro s z
  have l := s.all _ i; simp only [sz] at l
  exact .pair (a:=a) (b:=b) (.tail _ i) (th (p ((s.cons (by omega)).cons (by omega)) z)
    (by intro b h; simp only [List.mem_cons] at *; grind only))
theorem impI (p : Prv M P d (a::Γ) b) : Prv M P (d+2) Γ (a.imp b) := by
  intro s z
  rw [sz_imp] at z
  refine .dn (a:=a.conj b.neg) (s.fit (by simp only [sz]; omega)) (.head _) (.pair (a:=a) (b:=b.neg) (.head _) ?_)
  exact th (p (s.cons (by omega)) (by omega)) (by intro b h; simp only [List.mem_cons] at *; grind only)
/-- Backward use of an implication in the context. -/
theorem mp (i : a.imp b ∈ Γ) (p : Prv M P d Γ a) : Prv M P (d+1) Γ b := by
  intro s z
  have l := s.all _ i; rw [sz_imp] at l
  refine .branch (a:=a) (b:=b.neg) (s.fit (by omega)) (s.fit (by simp only [sz]; omega)) (.tail _ i)
    (th (p s (by omega)) (by intro b h; simp only [List.mem_cons] at *; grind only)) ?_
  exact zeroTree (.clash b.neg (.tail _ (.head _)) (.head _))
/-- Forward use of an implication in the context. -/
theorem impE (i : a.imp b ∈ Γ) (p : Prv M P d Γ a) (q : Prv M P d (b::Γ) c) : Prv M P (d+2) Γ c := by
  intro s z
  have l := s.all _ i; rw [sz_imp] at l
  refine .branch (d:=d+1) (a:=a) (b:=b.neg) (s.fit (by omega)) (s.fit (by simp only [sz]; omega)) (.tail _ i)
    (((p s (by omega)).thin (Nat.le_succ d) (by intro b h; simp only [List.mem_cons] at *; grind only))) ?_
  exact .dn (a:=b) (s.fit (by omega)) (.head _) (th (q (s.cons (by omega)) z)
    (by intro b h; simp only [List.mem_cons] at *; grind only))
theorem iffI (p : Prv M P d (a::Γ) b) (q : Prv M P d (b::Γ) a) : Prv M P (d+3) Γ (a.iffF b) :=
  (p.impI).andI q.impI
theorem iff1 (i : a.iffF b ∈ Γ) (p : Prv M P d Γ a) : Prv M P (d+2) Γ b :=
  .andE (a:=a.imp b) (b:=b.imp a) i (.mp (.head _) (p.thin fun _ h => .tail _ (.tail _ h)))
theorem iff2 (i : a.iffF b ∈ Γ) (p : Prv M P d Γ b) : Prv M P (d+2) Γ a :=
  .andE (a:=a.imp b) (b:=b.imp a) i (.mp (.tail _ (.head _)) (p.thin fun _ h => .tail _ (.tail _ h)))
theorem orL (p : Prv M P d Γ a) : Prv M P (d+2) Γ (a.or b) := by
  intro s z
  rw [sz_or] at z
  refine .dn (a:=a.neg.conj b.neg) (s.fit (by simp only [sz]; omega)) (.head _) (.pair (a:=a.neg) (b:=b.neg) (.head _) ?_)
  exact th (p s (by omega)) (by intro b h; simp only [List.mem_cons] at *; grind only)
theorem orR (p : Prv M P d Γ b) : Prv M P (d+2) Γ (a.or b) := by
  intro s z
  rw [sz_or] at z
  refine .dn (a:=a.neg.conj b.neg) (s.fit (by simp only [sz]; omega)) (.head _) (.pair (a:=a.neg) (b:=b.neg) (.head _) ?_)
  exact th (p s (by omega)) (by intro b h; simp only [List.mem_cons] at *; grind only)
theorem orE (i : a.or b ∈ Γ) (p : Prv M P d (a::Γ) c) (q : Prv M P d (b::Γ) c) : Prv M P (d+2) Γ c := by
  intro s z
  have l := s.all _ i; rw [sz_or] at l
  refine .branch (d:=d+1) (a:=a.neg) (b:=b.neg) (s.fit (by simp only [sz]; omega)) (s.fit (by simp only [sz]; omega)) (.tail _ i)
    (.dn (a:=a) (s.fit (by omega)) (.head _) (th (p (s.cons (by omega)) z) ?_))
    (.dn (a:=b) (s.fit (by omega)) (.head _) (th (q (s.cons (by omega)) z) ?_))
  · intro b h; simp only [List.mem_cons] at *; grind only
  · intro b h; simp only [List.mem_cons] at *; grind only

/-! ### Quantifiers -/
theorem allI {a : Form (k::g)} (p : Prv M P d (more k Γ) a) : Prv M P (d+2) Γ (.all k a) := by
  intro s z
  rw [sz_all] at z
  refine .dn (a:=.ex k a.neg) (s.fit (by simp only [sz]; omega)) (.head _) (.fresh (a:=a.neg) (.head _) ?_)
  exact th (p (s.up (by omega)) (by omega))
    (by intro b h; simp only [more,List.map_cons,List.mem_cons] at *; grind only)
theorem all {a : Form (k::g)} (i : Form.all k a ∈ Γ) (x : V g k) : Prv M P (d+1) Γ (a.atV x) := by
  intro s z
  refine .useAt (a:=a.neg) x (s.fit (a:=a.neg.atV x) ?_) (.tail _ i) ?_
  · have l := s.all _ i; rw [sz_all] at l; simp only [sz_atV,sz]; omega
  · exact zeroTree (.clash (a.atV x).neg (.tail _ (.head _)) (.head _))
theorem allE {a : Form (k::g)} (i : Form.all k a ∈ Γ) (x : V g k) (p : Prv M P d (a.atV x::Γ) c) : Prv M P (d+2) Γ c := by
  intro s z
  have l := s.all _ i; rw [sz_all] at l
  refine .useAt (a:=a.neg) x (s.fit (a:=a.neg.atV x) (by simp only [sz_atV,sz]; omega)) (.tail _ i) ?_
  refine .dn (a:=a.atV x) (s.fit (by rw [sz_atV]; omega)) (.head _) (th (p (s.cons (by rw [sz_atV]; omega)) z) ?_)
  intro b h; simp only [List.mem_cons] at *; grind only
theorem exI {a : Form (k::g)} (x : V g k) (p : Prv M P d Γ (a.atV x)) : Prv M P (d+1) Γ (.ex k a) := by
  intro s z
  have l : sz a ≤ M := by simp only [sz] at z; omega
  refine .useAt (a:=a) x (s.fit (by rw [sz_atV]; omega)) (.head _) (th (p s (by rw [sz_atV]; omega)) ?_)
  intro b h; simp only [List.mem_cons] at *; grind only
theorem exE {a : Form (k::g)} (i : Form.ex k a ∈ Γ) (p : Prv M P d (a::more k Γ) (c.up k)) : Prv M P (d+1) Γ c := by
  intro s z
  have l := s.all _ i; simp only [sz] at l
  refine .fresh (a:=a) (.tail _ i) (th (p ((s.up (by omega)).cons (by omega)) (by rw [sz_up]; exact z)) ?_)
  intro b h; change b ∈ a::(c.up k).neg::more k Γ; simp only [List.mem_cons] at *; grind only
/-- Comprehension. -/
theorem collectI (a : Form (k::g)) (l : max (typeSlot k) (sz a) + 7 ≤ M)
    (p : Prv M P d (setDef a::more (pwr k) Γ) (c.up (pwr k))) : Prv M P (d+1) Γ c := by
  intro s z
  have r := rank_sz a; have e := dep_sz a; have f := slots_sz a; have t := s.ctx
  have sl : typeSlot (pwr k) ≤ M := by simp only [typeSlot]; omega
  refine .collect a (by unfold wid; omega) (by unfold wid; omega) ?_ (by unfold wid; omega) ?_
  · simp only [high]; unfold wid; omega
  · refine th (p ((s.up sl).cons (by rw [sz_setDef]; exact l)) (by rw [sz_up]; exact z)) ?_
    intro b h; change b ∈ setDef a::(c.up (pwr k)).neg::more (pwr k) Γ; simp only [List.mem_cons] at *; grind only

/-! ### Equality -/
theorem extI {x y : V g (pwr k)} (u : V g (pwr (pwr k))) (i : same x y ∈ Γ) (j : Form.mem u x ∈ Γ) :
    Prv M P d Γ (.mem u y) := by
  intro s _
  exact zeroTree (.ext x y u (by have := s.ctx; unfold wid; omega) (.tail _ i) (.tail _ j) (.head _))
theorem replace (a : Form (n::g)) (x y : VN g) (i : eqF x y ∈ Γ) (j : a.atV x ∈ Γ) :
    Prv M P (d+1) Γ (a.atV y) := by
  intro _ _
  exact .replace a x y (.tail _ i) (.tail _ j) (zeroTree (.clash (a.atV y) (.head _) (.tail _ (.head _))))

/-! ### Numbers -/
/-- Every true numerical clause may be used. -/
theorem arith {b : Numeric g} (u : ∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) → b v) : Prv M P d Γ (.ar b) := by
  intro _ _
  refine zeroTree (.arithmetic fun v h n => n b (.head _) (u v fun a i => h a (.tail _ i)))
theorem arithF (u : ∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) → False) : Prv M P d Γ c := by
  intro _ _
  exact zeroTree (.arithmetic fun v h _ => u v fun a i => h a (.tail _ i))
/-- A new number below a cap. -/
theorem number (r : Cap g) (a : Numeric (n::g)) (e : depth r ≤ P) (t : Total r a)
    (p : Prv M P d (.ar a::more n Γ) (c.up n)) : Prv M P (d+1) Γ c := by
  intro s z
  refine .number r a e t (th (p ((s.up (k:=n) s.three).cons (Nat.zero_le _)) (by rw [sz_up]; exact z)) ?_)
  intro b h; change b ∈ .ar a::(c.up n).neg::more n Γ; simp only [List.mem_cons] at *; grind only
/-- Every level has an object. -/
theorem some (k : Lev) (l : typeSlot k ≤ M) (p : Prv M P d (more k Γ) (c.up k)) : Prv M P (d+1) Γ c := by
  intro s z
  refine .nonempty k (th (p (s.up l) (by rw [sz_up]; exact z)) ?_)
  intro b h; change b ∈ (c.up k).neg::more k Γ; simp only [List.mem_cons] at *; grind only
/-- Numerical induction. -/
theorem induct (a : Form (n::g)) (x : VN g) (l : sz a + 1 ≤ M)
    (p : Prv M P d (zeroF .z::more n Γ) a)
    (q : Prv M P d (succF (.s .z) .z::a.up n::more n (more n Γ)) (a.ren (keepArg n n))) :
    Prv M P (d+1) Γ (a.atV x) := by
  intro s z
  have z1 := s.up (k:=n) s.three
  refine .induction a x (z1.fit (by omega)) (.head _) (th (p (z1.cons (Nat.zero_le _)) (by omega)) ?_)
    (th (q (((z1.up (k:=n) s.three).cons (by rw [sz_up]; omega)).cons (Nat.zero_le _)) (by rw [sz_ren]; omega)) ?_)
  · intro b h; simp only [more,List.map_cons,List.mem_cons] at *; grind only
  · intro b h; simp only [more,List.map_cons,List.mem_cons] at *; grind only
end Prv
end FiniteTypes
