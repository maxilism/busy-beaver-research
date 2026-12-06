import Std

namespace HChange
inductive Q where
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R | S | T | U | Z
  deriving DecidableEq
inductive Dir where | L | R
structure Cmd where
  w : Bool
  d : Dir
  target : Q

def row : Q → Option (Cmd × Cmd)
  | .A => some (⟨true, .L, .B⟩, ⟨false, .L, .B⟩)
  | .B => some (⟨true, .L, .C⟩, ⟨true, .L, .A⟩)
  | .C => some (⟨true, .R, .D⟩, ⟨true, .L, .E⟩)
  | .D => some (⟨false, .R, .F⟩, ⟨true, .R, .G⟩)
  | .E => some (⟨true, .L, .H⟩, ⟨false, .L, .C⟩)
  | .F => some (⟨true, .R, .I⟩, ⟨false, .R, .J⟩)
  | .G => some (⟨false, .R, .K⟩, ⟨true, .R, .L⟩)
  | .H => some (⟨false, .R, .L⟩, ⟨true, .R, .K⟩)
  | .I => some (⟨true, .R, .M⟩, ⟨true, .R, .F⟩)
  | .J => some (⟨true, .L, .M⟩, ⟨true, .R, .F⟩)
  | .K => some (⟨false, .R, .N⟩, ⟨false, .R, .F⟩)
  | .L => some (⟨true, .R, .O⟩, ⟨false, .R, .P⟩)
  | .M => some (⟨false, .L, .B⟩, ⟨false, .R, .Q⟩)
  | .N => some (⟨true, .L, .R⟩, ⟨true, .R, .S⟩)
  | .O => some (⟨true, .L, .T⟩, ⟨true, .R, .Z⟩)
  | .P => some (⟨true, .R, .Q⟩, ⟨false, .R, .Q⟩)
  | .Q => some (⟨true, .L, .N⟩, ⟨true, .R, .P⟩)
  | .R => some (⟨false, .R, .G⟩, ⟨true, .L, .T⟩)
  | .S => some (⟨false, .L, .A⟩, ⟨false, .L, .U⟩)
  | .T => some (⟨true, .L, .R⟩, ⟨false, .L, .R⟩)
  | .U => some (⟨false, .L, .E⟩, ⟨true, .L, .S⟩)
  | .Z => none

structure Cfg where
  q : Q
  x : Int
  left : List Bool
  bit : Bool
  right : List Bool

def blank : Cfg := ⟨.A, 0, [], false, []⟩
-- Successor and predecessor on the two constructors of the integer line.
def east : Int → Int
  | .ofNat n => .ofNat (n+1)
  | .negSucc 0 => 0
  | .negSucc (n+1) => .negSucc n
def west : Int → Int
  | .ofNat 0 => -1
  | .ofNat (n+1) => .ofNat n
  | .negSucc n => .negSucc (n+1)

theorem turnBack (x : Int) : west (east x) = x := by
  cases x with
  | ofNat _ => rfl
  | negSucc n => cases n <;> rfl

def move (c : Cfg) (a : Cmd) : Cfg := match a.d with
  | .L => ⟨a.target, west c.x, c.left.tail, c.left.headD false, a.w :: c.right⟩
  | .R => ⟨a.target, east c.x, a.w :: c.left, c.right.headD false, c.right.tail⟩

-- Index zero is the immediate neighbor on either ray.
def ray : Nat → List Bool → Bool
  | 0, xs => xs.headD false
  | k+1, xs => ray k xs.tail

theorem outsideBlank (k : Nat) : ray k [] = false := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

-- View from the new head after writing w. These formulas hold for empty rays too.
theorem moveRight (c : Cfg) (q : Q) (w : Bool) (k : Nat) :
    let s := move c ⟨w,.R,q⟩
    s.bit = ray 0 c.right ∧ ray 0 s.left = w ∧
    ray (k+1) s.left = ray k c.left ∧ ray k s.right = ray (k+1) c.right :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem moveLeft (c : Cfg) (q : Q) (w : Bool) (k : Nat) :
    let s := move c ⟨w,.L,q⟩
    s.bit = ray 0 c.left ∧ ray 0 s.right = w ∧
    ray (k+1) s.right = ray k c.right ∧ ray k s.left = ray (k+1) c.left :=
  ⟨rfl,rfl,rfl,rfl⟩

def hit (c : Cfg) : Bool := c.q == .H && c.bit
def step (alt : Bool) (c : Cfg) : Cfg :=
  if alt && hit c then move c ⟨false, .R, .E⟩ else
    match row c.q with
    | none => c
    | some (a,b) => move c (if c.bit then b else a)

-- Zero remaining transitions is successful precisely at Z, not before.
def First (alt : Bool) : Nat → Cfg → Cfg → Prop
  | 0, c, f => c.q = .Z ∧ c = f
  | n+1, c, f => c.q ≠ .Z ∧ First alt n (step alt c) f

def visits : Nat → Cfg → Nat
  | 0, _ => 0
  | n+1, c => (if hit c then 1 else 0) + visits n (step false c)

def Good (c : Cfg) := c.q = .H → c.right.headD false = true

theorem incoming (c : Cfg) : Good (step false c) := by
  obtain ⟨q,x,l,b,r⟩ := c
  cases q <;> cases b <;> intro h <;> first | rfl | contradiction

theorem ordinary (c : Cfg) (h : hit c = false) : step true c = step false c := by
  unfold step
  rw [h]
  rfl

-- Package the detour, including the liveness of every intermediate state.
theorem block (c : Cfg) (g : Good c) (hh : hit c = true) :
    (step false c).q = .K ∧ hit (step false c) = false ∧
    (step true c).q ≠ .Z ∧ (step true (step true c)).q ≠ .Z ∧
    (step true (step true (step true c))).q ≠ .Z ∧
    step true (step true (step true (step true c))) = step false (step false c) := by
  obtain ⟨q,x,l,b,r⟩ := c
  cases q <;> try contradiction
  cases b <;> try contradiction
  have hr := g rfl
  cases r with
  | nil => contradiction
  | cons a r =>
    change a = true at hr
    subst a
    refine ⟨rfl,rfl,by intro h; contradiction,by intro h; contradiction,by intro h; contradiction,?_⟩
    change Cfg.mk _ (east (east (west (east x)))) _ _ _ = Cfg.mk _ (east (east x)) _ _ _
    rw [turnBack]
    rfl

theorem simulate (t : Nat) (c f : Cfg) (g : Good c) (run : First false t c f) :
    First true (t + 2 * visits t c) c f := by
  induction t using Nat.strongRecOn generalizing c with
  | ind t ih =>
    cases t with
    | zero => exact run
    | succ n =>
      obtain ⟨live, tail⟩ := run
      cases hh : hit c with
      | false =>
        have rest := ih n (Nat.lt_succ_self n) _ (incoming c) tail
        rw [show n+1 + 2*visits (n+1) c = (n+2*visits n (step false c))+1 by
              rw [visits, hh, ite_eq_right Bool.false_ne_true, Nat.zero_add, Nat.succ_add]]
        exact ⟨live, ordinary c hh ▸ rest⟩
      | true =>
        obtain ⟨k, nohit, e, cc, d, join⟩ := block c g hh
        cases n with
        | zero => have z := tail.1; rw [k] at z; contradiction
        | succ m =>
          have rest := ih m (Nat.lt_succ_of_lt (Nat.lt_succ_self m)) _ (incoming _) tail.2
          rw [show m+1+1 + 2*visits (m+1+1) c = (m+2*visits m (step false (step false c)))+4 by
                rw [visits, hh, ite_eq_left rfl, visits, nohit, ite_eq_right Bool.false_ne_true,
                    Nat.zero_add, Nat.one_add, Nat.mul_succ, Nat.succ_add, Nat.succ_add,
                    ← Nat.add_assoc m _ 2]]
          exact ⟨live,e,cc,d,join ▸ rest⟩

-- Padding is useful only for the prefix counter. It is NOT a definition of runtime.
theorem visitsZ (n : Nat) (c : Cfg) (hz : c.q = .Z) : visits n c = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : hit c = false := by unfold hit; rw [hz]; rfl
    have hs : step false c = c := by unfold step; rw [hz]; rfl
    rw [visits, h0, ite_eq_right Bool.false_ne_true, hs, ih]

theorem prefix_le (k t : Nat) (c f : Cfg) (h : First false t c f) : visits k c ≤ visits t c := by
  induction k generalizing t c with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases t with
    | zero => rw [visitsZ _ c h.1]; exact Nat.zero_le _
    | succ n => exact Nat.add_le_add_left (ih n _ h.2) _

set_option maxRecDepth 12000 in
theorem shortPrefix : visits 241 blank = 1 := by decide

theorem blank_transfer (T : Nat) (terminal : Cfg) (href : First false T blank terminal) :
    let V := visits T blank
    0 < V ∧ First true (T + 2 * V) blank terminal := by
  have hp := prefix_le 241 T blank terminal href
  rw [shortPrefix] at hp
  exact ⟨hp, simulate _ _ _ (by intro h; contradiction) href⟩

-- The independent finite replay supplies a value for the left-hand visit count.
theorem prefix_delay (k T : Nat) (f : Cfg) (href : First false T blank f) :
    T + 2 * visits k blank ≤ T + 2 * visits T blank :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (prefix_le k T blank f href)) T

#print axioms prefix_delay
#print axioms blank_transfer
end HChange
