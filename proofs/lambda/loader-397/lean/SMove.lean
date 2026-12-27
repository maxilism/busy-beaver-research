-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import SFrame
import GhostMove
/- Scheduled returns. Numeric labels, no positions and no regularity hypothesis.
   The real operator has a single explicit decoder on all old tags. -/
set_option autoImplicit false
namespace BBZ.DOne.Sched
open Driver Labels
open Ghost (Bound Use rank birth_rank rank_lt)
variable {o n i k r j x y : Nat} {A B C T : Tab} {t s : Row} {f g : Nat → Nat}

structure Copy (o : Nat) (A B : Tab) (f : Nat → Nat) : Prop where
  map : Map o A B f
  rows : ∀ t ∈ A, Row.shift f t ∈ B

theorem Copy.refl (o : Nat) (A : Tab) : Copy o A A id := ⟨Map.refl _ _,fun _ h => by rwa [shift_id]⟩
theorem Copy.left (o : Nat) (A B : Tab) : Copy o A (A++B) id :=
  ⟨Map.left _ _ _,fun _ h => by rw [shift_id]; exact List.mem_append_left _ h⟩
theorem Copy.comp (u : Copy o B C g) (v : Copy o A B f) : Copy o A C (g ∘ f) := by
  refine ⟨u.map.comp v.map,fun t b => ?_⟩
  have w := u.rows _ (v.rows t b); rwa [shift_twice] at w

structure Move (o n : Nat) (A : Tab) (t : Row) (i : Nat) : Prop where
  ho : 2 ≤ o
  fuel : Fuel o n
  bound : Bound o n A
  mem : t ∈ A
  low : i < o

def unpack (o n : Nat) (t : Row) (i z : Nat) :=
  if z < n then (if z < birth o i then z else t.f z) else z / n

namespace Move
variable (a : Move o n A t i)
include a

theorem small (b : s ∈ t.src) : tag o s < n := (a.bound (.sub a.mem (Use.tag a.ho b))).2

theorem saved (b : s ∈ t.src) : Tag o (exp o (rank o s)) (t.f (tag o s)) :=
  (a.bound (.image a.mem (Use.tag a.ho b))).1

theorem iff_hit (p : Tag o j x) (b : s ∈ t.src) : matchesAt o t (birth o i) x s ↔
    t.f (tag o s) = x ∧ s.k < i := by
  have h := a.saved b
  have ge := TagBound a.ho h
  rw [birth_rank] at ge
  unfold matchesAt
  rw [hit a.ho p h ge]
  have ord := birth_ord a.ho a.low (rank_lt a.ho s)
  rw [birth_rank] at ord
  have lo := a.low
  unfold rank at ord; omega

theorem higher (l : i < k) (h : k < o) : rename o n t (birth o i) (birth o k) = birth o k := by
  have lt := (birth_ord a.ho h a.low).mpr l
  rcases rename_spec o n t (birth o i) (birth o k) with ⟨_,e⟩|⟨s,b,u,_⟩
  · exact e.trans (ite_eq_left lt)
  · have p := (a.bound (.pure h)).1
    obtain ⟨eq,lo⟩ := (a.iff_hit p b).mp u
    have z := TagBound a.ho (a.saved b)
    rw [birth_rank,eq] at z
    have gt := (birth_ord a.ho a.low (Nat.lt_trans lo a.low)).mpr lo
    omega

theorem decode (e : Use o A x j) : unpack o n t i (rename o n t (birth o i) x) = x := by
  obtain ⟨p,l⟩ := a.bound e
  rcases rename_spec o n t (birth o i) x with ⟨_,q⟩|⟨s,b,u,q⟩
  · rw [q]; split
    · rename_i lt; rw [unpack,ite_eq_left l,ite_eq_left lt]
    · have hx := Nat.lt_of_lt_of_le (show 0 < birth o j from Nat.pow_pos (by have := a.ho;omega)) (TagBound a.ho p)
      have ge := Nat.le_mul_of_pos_right n hx
      have hn := a.fuel.two a.ho
      rw [unpack,ite_eq_right (Nat.not_lt_of_le ge),Nat.mul_div_cancel_left _ (by omega)]
  · obtain ⟨eq,low⟩ := (a.iff_hit p b).mp u
    have z := TagBound a.ho (a.bound (.sub a.mem (Use.tag a.ho b))).1
    rw [birth_rank] at z
    have gt := (birth_ord a.ho a.low (Nat.lt_trans low a.low)).mpr low
    rw [q,unpack,ite_eq_left (a.small b),ite_eq_right (by omega)]; exact eq

theorem undo (mp : Map o t.src A t.f) (e : Pos o t.src x j) (l : j < i) :
    rename o n t (birth o i) (t.f x) = x := by
  obtain ⟨w,b,rfl,rfl⟩ := e
  have p := a.saved b
  rcases rename_spec o n t (birth o i) (t.f (tag o w)) with ⟨none,_⟩|⟨s,m,u,q⟩
  · exact (none _ b ((a.iff_hit p b).mpr ⟨rfl,l⟩)).elim
  rw [q]; exact mp.inj ⟨s,m,rfl,rfl⟩ ⟨w,b,rfl,rfl⟩ ((a.iff_hit p m).mp u).1

theorem copy : Copy o A (glue t.src A (rename o n t (birth o i))) (rename o n t (birth o i)) := by
  let f := rename o n t (birth o i)
  have c : ∀ v ∈ A, Row.shift f v ∈ glue t.src A f :=
    fun v h => List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩)
  refine ⟨⟨?_,?_⟩,c⟩
  · rintro _ _ ⟨v,h,rfl,rfl⟩
    exact ⟨_,c v h,rfl,rfl⟩
  · rintro _ _ _ _ ⟨v,h,rfl,rfl⟩ ⟨w,m,rfl,rfl⟩ eq
    exact (a.decode (Use.tag a.ho h)).symm.trans ((congrArg (unpack o n t i) eq).trans (a.decode (Use.tag a.ho m)))

#print axioms copy
#print axioms undo
end Move
end BBZ.DOne.Sched
