-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import PWeak
set_option autoImplicit false
namespace BBZ.DOne.Port384.BoundedRow
open Phys
open Weak (Record)
open Ghost384.Saved (Tight Wide fresh)
open Udigit (tm_zero Later tm tm_lt)
open Spine (exitTime)

section
open Tiny
variable [L : Ladder] {o K h n m N x y z i j : Nat} {T U A : Tab} {t s r : Row}
/-- A kept name is bare and below the actor. A new name is a product and is fresh. -/
def Moved (o K n : Nat) (T : Tab) (t : Row) (x j : Nat) : Prop :=
  (Nam o T x j ∧ x = pl o j ∧ x < pl o t.k) ∨
  ∃ y, Nam o T y j ∧ pl o t.k ≤ y ∧ x = n*y ∧ Miss o t y ∧ (∀ z i, Nam o t.src z i → x ≠ z) ∧ ∀ i, i < K → x ≠ pl o i

abbrev act (o n : Nat) (t : Row) : Nat → Nat := prename o n (sh o t) (pl o t.k)

/-- What an accepted row does to one name. Restoring gives the tag of a saved row of the SAME height. -/
theorem act_kind (ho : 2 ≤ o) (g : Good o K) (d : Tame o K T) (ht : t ∈ T) (op : Live o t)
    (f : FreshAt o K n T t) (e : Nam o T x j) :
    (∃ s ∈ t.src, act o n t x = s.f (pl o s.k) ∧ j = s.k) ∨ Moved o K n T t (act o n t x) j := by
  have test {s : Row} (m : s ∈ t.src) : pmatch o (sh o t) (pl o t.k) x (sh o s) ↔
      t.f (s.f (pl o s.k)) = x ∧ t.k < s.k := by
    have a := Nam.image ht (Nam.tag (o:=o) m)
    have q := Tow.phit (i:=pl o t.k) ho (d.pow e) (d.pow a) (d.low a)
    simp only [gt_iff_lt] at q
    rw [g.iff (d.rng (.tag ht)).2 (d.rng a).2] at q
    exact q
  rcases prename_spec o n (sh o t) (pl o t.k) x with ⟨none,q⟩|⟨r,m,hit,q⟩
  · have miss : Miss o t x := fun s m l eq => none _ (submem o m) ((test m).mpr ⟨eq,l⟩)
    right
    by_cases c : x < pl o t.k
    · have b : x = pl o j := Decidable.byContradiction fun b => by have := d.small ht op e b; omega
      have q : act o n t x = x := q.trans (ite_eq_left c)
      rw [q]; exact .inl ⟨e,b,c⟩
    · have q : act o n t x = n*x := q.trans (ite_eq_right c)
      obtain ⟨a,b⟩ := f x j e (Nat.le_of_not_lt c) miss
      rw [q]; exact .inr ⟨x,e,Nat.le_of_not_lt c,rfl,miss,a,b⟩
  · rw [sh_src,shade_map] at m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    obtain ⟨eq,_⟩ := (test ms).mp hit
    have a := Nam.image ht (Nam.tag (o:=o) ms)
    rw [eq] at a
    exact .inl ⟨s,ms,q,d.uniq e a⟩

theorem ret_kind (ho : 2 ≤ o) (g : Good o K) (d : Tame o K T) (ht : t ∈ T) (op : Live o t)
    (f : FreshAt o K n T t) (e : Nam o (ret o n T t) x j) : Nam o t.src x j ∨ Moved o K n T t x j := by
  rcases glue_nam e with e1|⟨a,e1,rfl⟩
  · exact .inl e1
  · rcases act_kind ho g d ht op f e1 with ⟨s,m,q,rfl⟩|q
    · left
      change Nam o t.src (act o n t a) s.k
      rw [q]; exact .tag m
    · exact .inr q

end

inductive Factors (P : Nat → Prop) : Nat → Prop where
  | one : Factors P 1
  | mul {c p : Nat} : P c → Factors P p → Factors P (c*p)

theorem Factors.imp {P Q : Nat → Prop} {p : Nat} (f : Factors P p) (g : ∀ c, P c → c ∣ p → Q c) :
    Factors Q p := by
  induction f with
  | one => exact .one
  | @mul c p a _ ih =>
    exact .mul (g c a (Nat.dvd_mul_right c p)) (ih fun d b e => g d b (Nat.dvd_trans e (Nat.dvd_mul_left p c)))

section
variable [L : Ladder] {o K h n m x y z i j : Nat} {T U A : Tab} {t : Row}

/-- c is the entry counter of a reachable call of positive height. -/
def Counter (o K c : Nat) : Prop := ∃ h T, Reach o K [] o (h+1) T c

/-- A name is a label, or the product made by an open row at a reachable call no later than n. -/
inductive Born (o K : Nat) : Nat → Nat → Nat → Prop where
  | pure {n : Nat} (j : Nat) : Born o K n (pl o j) j
  | mul {n h c y j : Nat} {T : Tab} {t : Row} : Reach o K [] o (h+1) T c → c ≤ n → t ∈ T →
      t.f (pl o t.k) = pl o t.k → Nam o T y j → pl o t.k ≤ y → Tiny.Miss o t y → Wide c (pl o j) y → Born o K c y j → Born o K n (c*y) j

theorem Born.factors (b : Born o K n x j) :
    ∃ p, x = p * pl o j ∧ Factors (fun c => c ≤ n ∧ Counter o K c) p := by
  induction b with
  | pure j => exact ⟨1,(Nat.one_mul _).symm,.one⟩
  | mul r a _ _ _ _ _ _ _ ih =>
    obtain ⟨p,e,f⟩ := ih
    exact ⟨_*p,by rw [e,Nat.mul_assoc],
      .mul ⟨a,_,_,r⟩ (f.imp fun d q _ => ⟨Nat.le_trans q.1 a,q.2⟩)⟩

end
end BBZ.DOne.Port384.BoundedRow
