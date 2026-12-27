-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Tint397
/- All immediate sources stay under n even when the full table needs a larger bound. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
open Ghost (Use Split)
variable {o n B x j : Nat} {T : Tab} {t : Row}

namespace Shift397
abbrev op (o n : Nat) (t : Row) := rename o n (sh o t) (birth o (lev o t.k))

def decode (o n : Nat) (t : Row) (z : Nat) :=
  if z ≤ n then (if z < birth o (lev o t.k) then z else t.f z) else z / n

/-- Eliminate the fold on the shaded table, exposing the actual saved row. -/
theorem probe (ho : 2 ≤ o) (b : Bound o B T) (ht : t ∈ T) (p : Tint o j x) :
    ((∀ s ∈ t.src, t.f (tag o (sh o s)) = x → ¬lev o s.k < lev o t.k) ∧
      op o n t x = if x < birth o (lev o t.k) then x else n*x) ∨
    (∃ s ∈ t.src, (t.f (tag o (sh o s)) = x ∧ lev o s.k < lev o t.k) ∧
      op o n t x = tag o (sh o s)) := by
  rcases rename_spec o n (sh o t) (birth o (lev o t.k)) x with ⟨none,q⟩|⟨s,m,hit,q⟩
  · exact .inl ⟨fun s e eq l => none _ (submem o e) ((b.iff_hit ho ht p e).mpr ⟨eq,l⟩),q⟩
  · rw [sh_src,shade_map] at m
    obtain ⟨s,e,rfl⟩ := List.mem_map.mp m
    exact .inr ⟨s,e,(b.iff_hit ho ht p e).mp hit,q⟩

theorem laws (ho : 2 ≤ o) (b : Bound o B T) (v : Valid o T) (ht : t ∈ T) : Laws o n t := by
  refine ⟨v.lt ht,?_,?_⟩
  · intro k hi hk
    have p := (b (.pure hk)).1
    rcases probe (n:=n) ho b ht p with ⟨_,q⟩|⟨s,e,⟨eq,l⟩,_⟩
    · exact q.trans (ite_eq_left ((birth_ord ho hk (lev_lt ho _)).mpr hi))
    · have c := (b (.image ht (useTag ho e))).1
      rw [eq] at c
      have := p.unique ho c
      omega
  · intro s e l
    have u := useTag ho e
    have p := (b (.image ht u)).1
    rcases probe (n:=n) ho b ht p with ⟨none,_⟩|⟨a,m,⟨eq,_⟩,q⟩
    · exact (none _ e rfl l).elim
    · exact q.trans (v.inj ht (useTag ho m) u eq)

/-- One source for the three pieces of `Ghost.Split`, decoding and recoloring. -/
def Origin (o : Nat) (t : Row) (x j z : Nat) : Prop :=
  (lev o t.k < j ∧ j < o ∧ x = birth o j ∧ z = x) ∨
  (j < lev o t.k ∧ Use o t.src z j ∧ t.f z = x) ∨
  (¬Use o t.src z j)

theorem move (ho : 2 ≤ o) (f : Fuel o n) (w : n ≤ B) (b : Bound o B T)
    (bs : Bound o n t.src) (v : Valid o T) (ht : t ∈ T) (u : Use o T x j) :
    Origin o t x j (op o n t x) ∧ decode o n t (op o n t x) = x ∧
    Tint o j (op o n t x) ∧ op o n t x ≤ n*B := by
  obtain ⟨p,bx⟩ := b u
  have hn := f.two ho
  have le : B ≤ n*B := Nat.le_mul_of_pos_left _ (by omega)
  have l := lev_lt ho t.k
  rcases probe (n:=n) ho b ht p with ⟨_,q⟩|⟨s,e,⟨eq,lo⟩,q⟩
  · rw [q]; split
    · rename_i sm
      have hi := (birth_ord ho u.lt l).mp (Nat.lt_of_le_of_lt (p.ge ho) sm)
      have xn := Nat.le_of_lt (Nat.lt_trans sm (birth_lt ho f _))
      refine ⟨.inl ⟨hi,u.lt,?_,rfl⟩,?_,p,Nat.le_trans bx le⟩
      · exact (p.big ho).resolve_right (Nat.not_le_of_lt
          (Nat.lt_trans sm (birth_lt ho (Fuel.first ho) _)))
      · rw [decode,ite_eq_left xn,ite_eq_left sm]
    · rename_i ge
      have cut : 2 ≤ birth o (lev o t.k) := by
        rw [birth_lev (v.lt ht)]; exact Nat.le_trans ho (pow_ge ho (v.pos ht))
      have hx : 2 ≤ x := Nat.le_trans cut (Nat.le_of_not_lt ge)
      have gt : n < n*x := Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left n hx)
      refine ⟨.inr (.inr fun bad => Nat.not_le_of_lt gt (bs bad).2),?_,
        p.fresh ho f hx,Nat.mul_le_mul_left n bx⟩
      rw [decode,ite_eq_right (Nat.not_le_of_lt gt),Nat.mul_div_cancel_left _ (by omega)]
  · have us := useTag ho e
    have c := (b (.image ht us)).1
    rw [eq] at c
    have same := p.unique ho c
    obtain ⟨ps,sz⟩ := bs us
    have lt := Nat.lt_of_lt_of_le ((birth_ord ho l us.lt).mpr lo) (ps.ge ho)
    rw [q,same]
    refine ⟨.inr (.inl ⟨lo,us,eq⟩),?_,ps,Nat.le_trans sz (Nat.le_trans w le)⟩
    rw [decode,ite_eq_left sz,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt))]; exact eq
end Shift397

open Shift397 in
/-- B=n is the warm case. B=n² gives the temporarily relaxed one. -/
theorem back397 (ho : 2 ≤ o) (f : Fuel o n) (w : n ≤ B) (b : Bound o B T)
    (src : ∀ a ∈ T, Bound o n a.src) (v : Valid o T) (ht : t ∈ T) :
    Laws o n t ∧ Split o T t (lev o t.k) (rename o n (sh o t) (birth o (lev o t.k))) ∧
    Bound o (n*B) (ret o n T t) ∧ (∀ a ∈ ret o n T t, Bound o n a.src) ∧
    Valid o (ret o n T t) := by
  have mv := fun {x j} (u : Use o T x j) => Shift397.move ho f w b (src t ht) v ht u
  have i : Inj o T (op o n t) := by
    intro x j y k u u' eq
    exact (mv u).2.1.symm.trans ((congrArg (decode o n t) eq).trans (mv u').2.1)
  refine ⟨laws ho b v ht,⟨decode o n t,?_⟩,?_,?_,v.glue ht i⟩
  · intro x k u
    rcases (mv u).1 with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h,(mv u).2.1⟩)
  · have more : Bound o (n*B) T := b.relax (Nat.le_mul_of_pos_left _ (by have := f.two ho; omega))
    intro x k u
    unfold ret glue at u
    cases u with
    | pure l => exact more (.pure l)
    | sub m z =>
      rcases List.mem_append.mp m with d|d
      · exact more (.sub ht (.sub d z))
      obtain ⟨a,e,rfl⟩ := List.mem_map.mp d
      exact more (.sub e z)
    | image m z =>
      rcases List.mem_append.mp m with d|d
      · exact more (.sub ht (.image d z))
      obtain ⟨a,e,rfl⟩ := List.mem_map.mp d
      exact (mv (.image e (show Use o a.src _ k from z))).2.2
  · intro a e
    rcases List.mem_append.mp e with m|m
    · exact (src t ht).sub m
    obtain ⟨a,d,rfl⟩ := List.mem_map.mp m
    exact src a d

#print axioms back397
end BBZ.DOne.Rev
