-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- A height-one label affects only the open/closed status of its row.
import AuxRun
set_option autoImplicit false
namespace BBZ.DOne.Port384.Auxiliary
open Phys
open Udigit (tm tm_lt tm_two)

def High (o x : Nat) : Prop := tm o 3 ≤ x ∧ ∃ a, x = o^a

structure Tier (L : Ladder) (o : Nat) : Prop where
  ord : @Good L o o
  gap : 2 * hl L o 1 ≤ tm o 3
  high : ∀ k, 2 ≤ k → k < o → High o (hl L o k)

structure Match (L M : Ladder) (o : Nat) : Prop where
  ho : 4 ≤ o
  left : Tier L o
  right : Tier M o
  eq : ∀ k, 2 ≤ k → k < o → hl L o k = hl M o k

def LowPair (L M : Ladder) (o x y : Nat) : Prop :=
  (x = hl L o 1 ∧ y = hl M o 1) ∨ (2 * hl L o 1 ≤ x ∧ 2 * hl M o 1 ≤ y)

structure MapPair (L M : Ladder) (o : Nat) (f g : Nat → Nat) : Prop where
  low : LowPair L M o (f (hl L o 1)) (g (hl M o 1))
  high : ∀ x, High o x → High o (f x) ∧ f x = g x

structure Aligned (L M : Ladder) (o : Nat) (t u : Row) : Prop where
  pos : 0 < t.k
  small : t.k < o
  eq : t.k = u.k
  map : MapPair L M o t.f u.f

inductive Sync (L M : Ladder) (o : Nat) : Tab → Tab → Prop where
  | nil : Sync L M o [] []
  | cons {t u : Row} {A B : Tab} : Aligned L M o t u → Sync L M o t.src u.src →
    Sync L M o A B → Sync L M o (t::A) (u::B)

variable {L M : Ladder} {o h x y n : Nat} {t u s r : Row} {T U A B : Tab} {f g : Nat → Nat}
theorem Sync.append (a : Sync L M o T U) (b : Sync L M o A B) : Sync L M o (T++A) (U++B) := by
  induction a with
  | nil => exact b
  | cons p q _ _ ih => exact .cons p q ih

theorem Sync.put (a : Sync L M o T U) (p : 0 < h) (k : h < o) : Sync L M o (put h T) (put h U) :=
  a.append (.cons ⟨p,k,rfl,⟨.inl ⟨rfl,rfl⟩,fun _ b => ⟨b,rfl⟩⟩⟩ a .nil)

theorem Sync.shift (a : Sync L M o T U) (lo : ∀ x y, LowPair L M o x y → LowPair L M o (f x) (g y))
    (hi : ∀ x, High o x → High o (f x) ∧ f x = g x) :
    Sync L M o (T.map (Row.shift f)) (U.map (Row.shift g)) := by
  induction a with
  | nil => exact .nil
  | @cons t u _ _ p q _ _ ih =>
    refine .cons ⟨p.pos,p.small,p.eq,⟨lo _ _ p.map.low,?_⟩⟩ q ih
    intro x hx
    obtain ⟨b,e⟩ := p.map.high x hx
    obtain ⟨c,d⟩ := hi _ b
    exact ⟨c,d.trans (congrArg g e)⟩

theorem Sync.exists_left (a : Sync L M o T U) (e : u ∈ U) : ∃ t ∈ T, Aligned L M o t u := by
  induction a with
  | nil => cases e
  | cons p _ _ _ ih =>
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,.head _,p⟩
    obtain ⟨t,ht,b⟩ := ih e
    exact ⟨t,.tail _ ht,b⟩

theorem Sync.exists_right (a : Sync L M o T U) (e : t ∈ T) : ∃ u ∈ U, Aligned L M o t u := by
  induction a with
  | nil => cases e
  | cons p _ _ _ ih =>
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,.head _,p⟩
    obtain ⟨u,hu,b⟩ := ih e
    exact ⟨u,.tail _ hu,b⟩

def tag (L : Ladder) (o : Nat) (t : Row) := t.f (hl L o t.k)
def step (L : Ladder) (o n : Nat) (t : Row) := @prename L o n (sh o t) (hl L o t.k)

theorem Aligned.high (a : Aligned L M o t u) (p : Match L M o) (l : 2 ≤ t.k) :
    High o (tag L o t) ∧ tag L o t = tag M o u := by
  obtain ⟨b,e⟩ := a.map.high _ (p.left.high _ l a.small)
  exact ⟨b,e.trans (congrArg u.f ((p.eq _ l a.small).trans (congrArg (hl M o) a.eq)))⟩

theorem Aligned.gate (a : Aligned L M o t u) (p : Match L M o) :
    (tag L o t = hl L o t.k → tag M o u = hl M o u.k) ∧
    (2*hl L o t.k ≤ tag L o t → 2*hl M o u.k ≤ tag M o u) := by
  have k := a.pos
  by_cases l : 2 ≤ t.k
  · rw [←(a.high p l).2,←a.eq,←p.eq _ l a.small]
    exact ⟨id,id⟩
  · have one : t.k = 1 := by omega
    have pos : 0 < hl L o 1 := @Ladder.pos L o _ (by have := p.ho;omega)
    unfold tag
    rw [←a.eq,one]
    rcases a.map.low with ⟨b,c⟩|⟨b,c⟩ <;> constructor <;> intro z <;> omega

/-- The bound is required only on the real inputs seen by the auxiliary fold. -/
def Floor (L : Ladder) (o : Nat) (t : Row) : Prop :=
  ∀ s ∈ t.src, hl L o s.k ≤ t.f (tag L o s)

theorem floor_inv [F : Ladder] {J : JTab} {v : JRow} {K : Nat} (I : Inv o K J) (m : v ∈ J) :
    Floor F o (lr v) := by
  intro s hs
  obtain ⟨s,ms,rfl⟩ := lt_inv hs
  exact I.deep.flat.low (.image m (.tag ms))

def test (L : Ladder) (o : Nat) (t : Row) (x : Nat) (s : Row) :=
  @pmatch L o (sh o t) (hl L o t.k) x (sh o s)

theorem test_above (p : Tier L o) (tK : t.k < o) (sk : s.k < o) (q : test L o t x s) :
    t.k < s.k := by
  change t.f (tag L o s) ≤ x ∧ hl L o s.k > hl L o t.k + x - t.f (tag L o s) at q
  exact (@Good.iff L o o _ _ p.ord tK sk).mp (by unfold pl;change hl L o t.k < hl L o s.k;omega)

theorem tests (p : Match L M o) (a : Aligned L M o t u) (b : Aligned L M o s r)
    (d : Floor L o t) (m : s ∈ t.src) (hx : High o x) :
    test L o t x s ↔ test M o u x r := by
  have tk := a.small
  have sk := b.small
  have eq := a.eq
  have eq' := b.eq
  have tp := a.pos
  by_cases h : t.k < s.k
  · obtain ⟨hi,e⟩ := b.high p (by omega)
    obtain ⟨hi',e'⟩ := a.map.high _ hi
    have z := e'.trans (congrArg u.f e)
    have l := d s m
    have v := p.eq s.k (by omega) sk
    have h' : u.k < r.k := by omega
    have m1 : hl L o t.k < hl L o s.k := @Good.mono L o o p.left.ord _ _ h sk
    have m2 : hl M o u.k < hl M o r.k := @Good.mono M o o p.right.ord _ _ h' (by omega)
    change (t.f (tag L o s) ≤ x ∧ hl L o s.k > hl L o t.k+x-t.f (tag L o s)) ↔
      (u.f (tag M o r) ≤ x ∧ hl M o r.k > hl M o u.k+x-u.f (tag M o r))
    rw [←z,←eq',←v]
    rw [←eq',←v] at m2
    have q : 2 ≤ o := by have := p.ho; omega
    rw [Tow.phit q hx.2 hi'.2 l,Tow.phit q hx.2 hi'.2 l]
    omega
  · exact ⟨fun q => (h (test_above p.left tk sk q)).elim,fun q => by
      have := test_above p.right (show u.k < o by omega) (show r.k < o by omega) q
      omega⟩
end BBZ.DOne.Port384.Auxiliary
