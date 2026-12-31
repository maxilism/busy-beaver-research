-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- Each multiplication records an invocation leading to the final table.
import Stamp
set_option autoImplicit false
namespace BBZ.DOne.Port384.TraceRow
open Phys
open Weak (Record)
open Ghost384.Saved (Tight Wide fresh)
open Udigit (tm_zero Later tm tm_lt)
open Spine (exitTime)

abbrev Suffix := Nat → Tab → Nat → Prop
section
variable [L : Ladder] {o K h n m x y z i j : Nat} {T U A : Tab} {t : Row}
variable {P Q : Suffix}

/-- An actual call, with the prefix processed before it and a continuation from its child. -/
def Link (P : Suffix) (o h n : Nat) (T : Tab) (t : Row) : Prop :=
  ∃ A B m, T = A ++ t::B ∧ SweepG o h T n A n m ∧ Laws o n t ∧ P t.k (ret o n T t) m

theorem Link.map (q : Link P o h n T t) (f : ∀ k S c, P k S c → Q k S c) : Link Q o h n T t := by
  obtain ⟨A,B,m,e,s,w,p⟩ := q
  exact ⟨A,B,m,e,s,w,f _ _ _ p⟩

def Tail (o H : Nat) (U : Tab) (N : Nat) : Suffix := fun k S c => Reach o k S c H U N

/-- A name is a label, or the product made by an open row at a reachable call no later than n. -/
inductive Born (P : Suffix) (o K : Nat) : Nat → Nat → Nat → Prop where
  | pure {n : Nat} (j : Nat) : Born P o K n (pl o j) j
  | mul {n h c y j : Nat} {T : Tab} {t : Row} : Reach o K [] o (h+1) T c → c ≤ n → t ∈ T →
      t.f (pl o t.k) = pl o t.k → Nam o T y j → pl o t.k ≤ y → Tiny.Miss o t y → Wide c (pl o j) y → Link P o h c T t → Born P o K c y j → Born P o K n (c*y) j

theorem Born.up (b : Born P o K n x j) (l : n ≤ m) : Born P o K m x j := by
  cases b with
  | pure => exact .pure _
  | mul r a ht op e f miss w step b => exact .mul r (Nat.le_trans a l) ht op e f miss w step b

theorem Born.map (b : Born P o K n x j) (f : ∀ k S c, P k S c → Q k S c) : Born Q o K n x j := by
  induction b with
  | pure => exact .pure _
  | mul r a ht op e l miss w step _ ih => exact .mul r a ht op e l miss w (step.map f) ih

theorem Born.erase (b : Born P o K n x j) : BoundedRow.Born o K n x j := by
  induction b with
  | pure => exact .pure _
  | mul r a ht op e l miss w _ _ ih => exact .mul r a ht op e l miss w ih

/-- The history of all current and all saved names. -/
structure Story (P : Suffix) (o K n : Nat) (T : Tab) : Prop where
  cur : ∀ {x j}, Nam o T x j → Born P o K n x j
  old : ∀ {z i}, Dn o T z i → Born P o K n z i

theorem Story.map (s : Story P o K n T) (f : ∀ k S c, P k S c → Q k S c) : Story Q o K n T :=
  ⟨fun e => (s.cur e).map f, fun e => (s.old e).map f⟩

theorem story_nil : Story P o K n [] :=
  ⟨fun e => (nam_nil e).elim,fun e => (dn_nil e).elim⟩

theorem story_put (s : Story P o K n T) (l : n ≤ m) : Story P o K m (put h T) := by
  constructor
  · intro x j e
    rcases put_nam e with e|⟨rfl,rfl⟩
    · exact (s.cur e).up l
    · exact .pure _
  · intro z i e
    rcases put_dn e with e|e
    · exact (s.old e).up l
    · exact (s.cur e).up l

theorem story_ret (ho : 2 ≤ o) (g : Good o K) (d : Tiny.Tame o K T) (ht : t ∈ T)
    (op : t.f (pl o t.k) = pl o t.k) (f : Tiny.FreshAt o K n T t) (r : Reach o K [] o (h+1) T n)
    (step : Link P o h n T t) (l : n ≤ m) (s : Story P o K n T) (z : Record o K T n) : Story P o K m (ret o n T t) := by
  constructor
  · intro x j e
    rcases BoundedRow.ret_kind ho g d ht op f e with e|⟨_,p,_⟩|⟨y,e',q,p,miss,_,_⟩
    · exact (s.old (.here ht e)).up l
    · rw [p]; exact .pure _
    · rw [p]; exact .mul r l ht op e' q miss (z.cur e') step (s.cur e')
  · intro z i e
    exact (s.old (glue_dn ht e)).up l
end

open BoundedRow (jump digit_lt)
open Ghost384.Saved (mono4 quad)
open Udigit (tm_two)
variable {o b : Nat}
section
variable [L : Ladder] {K i j n x : Nat}
variable {P : Suffix}
def Mark (P : Suffix) (o K i b : Nat) : Prop :=
  ∃ h T t y, Reach o K [] o (h+1) T b ∧ t ∈ T ∧ t.f (pl o t.k) = pl o t.k ∧
             Nam o T y i ∧ pl o t.k ≤ y ∧ Tiny.Miss o t y ∧ Link P o h b T t

theorem shape (ho : 4 ≤ o) (hb : Time o b) (hi : 2 ≤ pl o i) (born : Born P o K n x i) :
    ∃ u r, x = (b^o)^u*r*pl o i ∧ 0 < r ∧ r < b*b*b ∧ (r < b ∨ Mark P o K i b) := by
  have ho2 : 2 ≤ o := by omega
  have b2 : 2 ≤ b := by obtain ⟨t,rfl⟩ := hb; exact tm_two ho2 t
  have bb := mono4 (show 0 < b by omega)
  induction born with
  | pure i => exact ⟨0,1,by simp,by decide,by omega,.inl (by omega)⟩
  | @mul n h c y i T t r a ht op e l miss w step born ih =>
    obtain ⟨pc,hc⟩ := later_ge ho2 (reach_later r ⟨0,Udigit.From.refl _,tm_zero.symm⟩)
    by_cases big : b < c
    · obtain ⟨d,hd⟩ := jump ho2 hb pc big
      obtain ⟨u,z,ex,zz,sm,q⟩ := ih hi
      exact ⟨d+u,z,by rw [ex,hd,Nat.pow_add];simp only [Nat.mul_assoc],zz,sm,q⟩
    obtain ⟨p,eq,_⟩ := born.erase.factors
    have pp : 0 < p := by
      have low := w.low
      by_cases h0 : p = 0
      · rw [h0,Nat.zero_mul] at eq; omega
      · omega
    have small : p < c*c := by
      refine Nat.lt_of_mul_lt_mul_right (show p * pl o i < c*c * pl o i from ?_)
      rw [←eq]
      rcases Nat.lt_or_ge (pl o i) c with lt|ge
      · exact Nat.lt_of_lt_of_le (w.lt lt) (Nat.le_mul_of_pos_right _ (by omega))
      · exact w.ge ge
    have c3 : c*p < c*c*c := by
      rw [Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left small (by omega)
    refine ⟨0,c*p,by rw [Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,←eq], Nat.mul_pos (by omega) pp,?_,?_⟩
    · exact Nat.lt_of_lt_of_le c3 (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    · rcases Nat.lt_or_eq_of_le (show c ≤ b by omega) with lt|eqc
      · exact .inl (Nat.lt_of_lt_of_le c3 (Ghost384.Saved.cubeLe ho pc hb lt))
      · subst b; exact .inr ⟨h,T,t,y,r,ht,op,e,l,miss,step⟩

theorem forced (ho : 4 ≤ o) (hb : Time o (pl o j)) (hi : 2 ≤ pl o i)
    (p : Born P o K n x j) (q : Born P o K n (pl o i*x) i) : Mark P o K i (pl o j) := by
  have b2 : 2 ≤ pl o j := by obtain ⟨t,z⟩ := hb; rw [z]; exact tm_two (by omega) t
  obtain ⟨u,r,ex,r0,r3,_⟩ := shape ho hb b2 p
  obtain ⟨v,s,ey,s0,_,sm⟩ := shape ho hb hi q
  rcases sm with sb|ok
  · rw [Nat.mul_comm (pl o i) x] at ey
    have eq := Nat.eq_of_mul_eq_mul_right (show 0 < pl o i by omega) ey
    rw [ex,Nat.mul_assoc ((pl o j^o)^u)] at eq
    have rb := Nat.mul_lt_mul_of_pos_right r3 (show 0 < pl o j by omega)
    have big := quad (c:=pl o j) ho (by omega)
    have bs := Nat.le_mul_of_pos_left (pl o j) r0
    have a : 0 < pl o j^o := Nat.pow_pos (by omega)
    rcases Nat.lt_trichotomy u v with lt|rfl|lt
    · have := digit_lt a (Nat.lt_of_lt_of_le rb big) s0 lt; omega
    · have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos a) eq; omega
    · have := digit_lt a (show s < pl o j^o by omega) (show 0 < r*pl o j by omega) lt; omega
  · exact ok
end
end BBZ.DOne.Port384.TraceRow
