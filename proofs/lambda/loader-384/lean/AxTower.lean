-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import AxTransport
/- The ladder E_0 = o, E_(k+1) = E_k^E_k with starting counter E_o.
   Residues are taken modulo the exponent of E_o, not modulo o. -/
set_option autoImplicit false
namespace BBZ.DOne.Tow
open Driver (pow_ge)
open Phys

section
variable {o i j k l m n x y : Nat}

def ep (o : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => ep o k * o^(ep o k)

def E (o k : Nat) := o^(ep o k)

theorem E_zero (o : Nat) : E o 0 = o := by rw [E,ep,Nat.pow_one]
theorem E_succ (o k : Nat) : E o (k+1) = (E o k)^(E o k) := by
  show o^(ep o k * o^(ep o k)) = (o^(ep o k))^(o^(ep o k))
  exact Nat.pow_mul ..

theorem ep_pos (ho : 2 ≤ o) (k : Nat) : 1 ≤ ep o k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.mul_pos ih (Nat.pow_pos (by omega))

theorem ep_step (ho : 2 ≤ o) (k : Nat) : ep o k < ep o (k+1) := by
  have p := ep_pos ho k
  have q := Nat.mul_le_mul_left (ep o k) (Nat.le_trans ho (pow_ge ho p))
  show ep o k < ep o k * o^(ep o k)
  omega

theorem ep_mono (ho : 2 ≤ o) (h : k < l) : ep o k < ep o l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|rfl
    · exact Nat.lt_trans (ih h) (ep_step ho _)
    · exact ep_step ho _

theorem ep_inj (ho : 2 ≤ o) (e : ep o k = ep o l) : k = l := by
  rcases Nat.lt_trichotomy k l with h|h|h
  · have := ep_mono ho h; omega
  · exact h
  · have := ep_mono ho h; omega

instance tower : Ladder := ⟨fun o j => E o (o-1-j),fun h => Nat.pow_pos (by omega)⟩

theorem lab_eq (o j : Nat) : lab o j = o^(ep o (o-1-j)) := rfl

theorem lab_two (ho : 2 ≤ o) (j : Nat) : 2 ≤ lab o j :=
  Nat.le_trans ho (pow_ge ho (ep_pos ho _))

theorem lab_lev (h : k < o) : lab o (lev o k) = E o k := by
  show E o (o-1-(o-1-k)) = E o k
  rw [show o-1-(o-1-k) = k by omega]

theorem lab_ord (ho : 2 ≤ o) (hk : k < o) (hl : l < o) : lab o k < lab o l ↔ l < k := by
  rw [lab_eq,lab_eq]
  constructor
  · intro h
    refine Nat.lt_of_not_ge fun p => Nat.not_le_of_lt h (Nat.pow_le_pow_right (by omega) ?_)
    rcases Nat.lt_or_eq_of_le p with q|rfl
    · exact Nat.le_of_lt (ep_mono ho (by omega))
    · exact Nat.le_refl _
  · intro h; exact Nat.pow_lt_pow_right ho (ep_mono ho (by omega))

theorem top_double (ho : 2 ≤ o) (j : Nat) : 2 * lab o j ≤ E o o := by
  have h : ep o (o-1-j) + 1 ≤ ep o o := ep_mono ho (by omega)
  have p := Nat.pow_le_pow_right (show 0 < o by omega) h
  rw [Nat.pow_succ] at p
  have q := Nat.mul_le_mul_left (o^(ep o (o-1-j))) ho
  rw [lab_eq]; unfold E; omega

theorem top_four (ho : 2 ≤ o) : 4 ≤ E o o := by
  have := top_double ho 0; have := lab_two ho 0; omega

/-- Every counter in the round. The start is the case m = 1. -/
def Fuel (o n : Nat) : Prop := ∃ m, 1 ≤ m ∧ n = o^(ep o o * m)

theorem Fuel.large (_ho : 2 ≤ o) (f : Fuel o n) : E o o ≤ n := by
  obtain ⟨m,h,rfl⟩ := f
  exact Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ h)

theorem Fuel.two (f : Fuel o n) (ho : 2 ≤ o) : 2 ≤ n := by
  have := f.large ho; have := top_four ho; omega

theorem Fuel.raise (f : Fuel o n) (_ho : 2 ≤ o) (hm : 1 ≤ m) : Fuel o (n^m) := by
  obtain ⟨k,h,rfl⟩ := f
  exact ⟨k*m,Nat.mul_pos h hm,by rw [←Nat.pow_mul,Nat.mul_assoc]⟩

theorem Fuel.first (_ho : 2 ≤ o) : Fuel o (E o o) := ⟨1,Nat.le_refl _,by rw [Nat.mul_one]; rfl⟩

theorem lab_lt (ho : 2 ≤ o) (f : Fuel o n) (k : Nat) : lab o k < n := by
  have := top_double ho k; have := lab_two ho k; have := f.large ho; omega

/-- The level is the exponent modulo ep o o. No residue is zero. -/
def Tint (o j x : Nat) := j < o ∧ ∃ m, x = o^(ep o (o-1-j) + ep o o * m)

theorem Tint.born (l : j < o) : Tint o j (lab o j) :=
  ⟨l,0,by rw [Nat.mul_zero,Nat.add_zero]; rfl⟩

theorem Tint.unique (p : Tint o j x) (ho : 2 ≤ o) (q : Tint o k x) : j = k := by
  obtain ⟨lj,m,rfl⟩ := p
  obtain ⟨lk,n,h⟩ := q
  have e : ep o (o-1-j) + ep o o * m = ep o (o-1-k) + ep o o * n := by
    rcases Nat.lt_trichotomy (ep o (o-1-j) + ep o o * m) (ep o (o-1-k) + ep o o * n) with l|l|l
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right ho l) h).elim
    · exact l
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right ho l) h.symm).elim
  have t := congrArg (fun z => z % ep o o) e
  have a := ep_mono ho (show o-1-j < o by omega)
  have b := ep_mono ho (show o-1-k < o by omega)
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at t
  have := ep_inj ho t
  omega

theorem Tint.ge (p : Tint o j x) (ho : 2 ≤ o) : lab o j ≤ x := by
  obtain ⟨_,m,rfl⟩ := p
  exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)

theorem Tint.big (p : Tint o j x) (ho : 2 ≤ o) : x = lab o j ∨ E o o ≤ x := by
  obtain ⟨_,m,rfl⟩ := p
  cases m with
  | zero => left; rw [Nat.mul_zero,Nat.add_zero]; rfl
  | succ m => right; exact Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ]; omega)

theorem Tint.fresh (p : Tint o j x) (_ho : 2 ≤ o) (f : Fuel o n) (_hx : 2 ≤ x) :
    Tint o j (n*x) := by
  obtain ⟨l,m,rfl⟩ := p
  obtain ⟨k,_,rfl⟩ := f
  refine ⟨l,k+m,?_⟩
  rw [←Nat.pow_add,Nat.mul_add]
  congr 1; omega

/-- All labels are powers of o, so distinct ones differ by a factor two. -/
theorem phit (ho : 2 ≤ o) (u : ∃ a, x = o^a) (v : ∃ b, y = o^b) (l : j ≤ y) :
    y ≤ x ∧ j > i+x-y ↔ y = x ∧ j > i := by
  constructor
  · rintro ⟨le,gt⟩
    have e : y = x := by
      refine Nat.le_antisymm le (Nat.le_of_not_lt ?_)
      intro bad
      obtain ⟨a,rfl⟩ := u
      obtain ⟨b,rfl⟩ := v
      have s : b < a := Nat.lt_of_not_ge fun r =>
        Nat.not_le_of_lt bad (Nat.pow_le_pow_right (by omega) r)
      have p := Nat.pow_le_pow_right (show 0 < o by omega) (show b+1 ≤ a from s)
      rw [Nat.pow_succ] at p
      have z := Nat.mul_le_mul_left (o^b) ho
      omega
    exact ⟨e,by omega⟩
  · omega
end

section -- Tint397, first part
variable {o j k x y B n : Nat} {T : Tab} {s t : Row} {u : Nat → Nat}
open Virt (Use)
def Bound (o B : Nat) (T : Tab) := ∀ ⦃x j⦄, Use o T x j → Tint o j x ∧ x ≤ B

def Inj (o : Nat) (T : Tab) (u : Nat → Nat) :=
  ∀ ⦃x j y k⦄, Use o T x j → Use o T y k → u x = u y → x = y

/-- Only demanded at positive heights. -/
inductive Valid (o : Nat) : Tab → Prop where
  | mk {T : Tab} (pos : ∀ ⦃t : Row⦄, t ∈ T → 0 < t.k) (lt : ∀ ⦃t : Row⦄, t ∈ T → t.k < o)
      (inj : ∀ ⦃t : Row⦄, t ∈ T → Inj o t.src t.f) (sub : ∀ ⦃t : Row⦄, t ∈ T → Valid o t.src) : Valid o T

theorem Valid.pos (v : Valid o T) (e : t ∈ T) : 0 < t.k := by
  cases v with | mk p _ _ _ => exact p e
theorem Valid.lt (v : Valid o T) (e : t ∈ T) : t.k < o := by
  cases v with | mk _ l _ _ => exact l e
theorem Valid.inj (v : Valid o T) (e : t ∈ T) : Inj o t.src t.f := by
  cases v with | mk _ _ i _ => exact i e
theorem Valid.sub (v : Valid o T) (e : t ∈ T) : Valid o t.src := by
  cases v with | mk _ _ _ b => exact b e

theorem Valid.empty (o : Nat) : Valid o [] := by
  constructor <;> intro t e <;> cases e

theorem Valid.grow (v : Valid o T) (pos : 0 < k) (lt : k < o) : Valid o (put k T) := by
  constructor <;> intro t e <;> rcases List.mem_append.mp e with m|m
  · exact v.pos m
  · cases List.mem_singleton.mp m; exact pos
  · exact v.lt m
  · cases List.mem_singleton.mp m; exact lt
  · exact v.inj m
  · cases List.mem_singleton.mp m; exact fun _ _ _ _ _ _ eq => eq
  · exact v.sub m
  · cases List.mem_singleton.mp m; exact v

theorem Valid.glue (v : Valid o T) (e : t ∈ T) (i : Inj o T u) : Valid o (glue t.src T u) := by
  have w := v.sub e
  constructor <;> intro s b <;> rcases List.mem_append.mp b with m|m
  · exact w.pos m
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp m; exact v.pos (t:=a) h
  · exact w.lt m
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp m; exact v.lt (t:=a) h
  · exact w.inj m
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    intro x j y k p q eq
    exact v.inj h p q (i (.image h p) (.image h q) eq)
  · exact w.sub m
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp m; exact v.sub (t:=a) h
end

section -- Tint397, second part
variable {o j k x y B n : Nat} {T : Tab} {s t : Row} {u : Nat → Nat}
open Virt (Use)
theorem useTag (ho : 2 ≤ o) (e : s ∈ T) : Use o T (ptag o (sh o s)) (lev o s.k) :=
  Use.image (t:=s) e (.pure (lev_lt ho _))

theorem Bound.relax (b : Bound o B T) (h : B ≤ n) : Bound o n T :=
  fun _ _ e => ⟨(b e).1,Nat.le_trans (b e).2 h⟩

theorem Bound.sub (b : Bound o B T) (e : t ∈ T) : Bound o B t.src := fun _ _ p => b (.sub e p)

theorem Bound.empty (ho : 2 ≤ o) : Bound o (E o o) [] := by
  intro x j e
  cases e with
  | pure l => exact ⟨.born l,Nat.le_of_lt (lab_lt ho (Fuel.first ho) j)⟩
  | sub b _ | image b _ => cases b

theorem Bound.grow (b : Bound o B T) (k : Nat) : Bound o B (put k T) := by
  intro x j e
  apply b
  cases e with
  | pure l => exact .pure l
  | sub m p =>
    rcases List.mem_append.mp m with m|m
    · exact .sub m p
    cases List.mem_singleton.mp m; exact p
  | image m p =>
    rcases List.mem_append.mp m with m|m
    · exact .image m p
    cases List.mem_singleton.mp m; exact p

theorem Bound.gate (b : Bound o B T) (ho : 2 ≤ o) (e : t ∈ T) :
    t.f (lab o (lev o t.k)) = lab o (lev o t.k) ∨
    2 * lab o (lev o t.k) ≤ t.f (lab o (lev o t.k)) := by
  rcases (b (useTag ho e)).1.big ho with h|h
  · exact .inl h
  · exact .inr (Nat.le_trans (top_double ho _) h)

theorem Bound.iff_hit (b : Bound o B T) (ho : 2 ≤ o) (ht : t ∈ T) (p : Tint o j x)
    (e : s ∈ t.src) : pmatch o (sh o t) (lab o (lev o t.k)) x (sh o s) ↔
    t.f (ptag o (sh o s)) = x ∧ lev o s.k < lev o t.k := by
  have q := (b (.image ht (useTag ho e))).1
  have ge := q.ge ho
  obtain ⟨_,_,px⟩ := p
  obtain ⟨_,_,py⟩ := q
  simp only [pmatch,sh_f,sh_k]
  rw [phit ho ⟨_,px⟩ ⟨_,py⟩ ge,gt_iff_lt,lab_ord ho (lev_lt ho t.k) (lev_lt ho s.k)]
end

section -- Move397
open Virt (Use Split)
variable {o n B x j : Nat} {T : Tab} {t : Row}

namespace Shift397
abbrev op (o n : Nat) (t : Row) := prename o n (sh o t) (lab o (lev o t.k))

def decode (o n : Nat) (t : Row) (z : Nat) :=
  if z ≤ n then (if z < lab o (lev o t.k) then z else t.f z) else z / n

/-- Eliminate the fold on the shaded table, exposing the actual saved row. -/
theorem probe (ho : 2 ≤ o) (b : Bound o B T) (ht : t ∈ T) (p : Tint o j x) :
    ((∀ s ∈ t.src, t.f (ptag o (sh o s)) = x → ¬lev o s.k < lev o t.k) ∧
      op o n t x = if x < lab o (lev o t.k) then x else n*x) ∨
    (∃ s ∈ t.src, (t.f (ptag o (sh o s)) = x ∧ lev o s.k < lev o t.k) ∧
      op o n t x = ptag o (sh o s)) := by
  rcases prename_spec o n (sh o t) (lab o (lev o t.k)) x with ⟨none,q⟩|⟨s,m,hit,q⟩
  · exact .inl ⟨fun s e eq l => none _ (submem o e) ((b.iff_hit ho ht p e).mpr ⟨eq,l⟩),q⟩
  · rw [sh_src,shade_map] at m
    obtain ⟨s,e,rfl⟩ := List.mem_map.mp m
    exact .inr ⟨s,e,(b.iff_hit ho ht p e).mp hit,q⟩

theorem laws (ho : 2 ≤ o) (b : Bound o B T) (v : Valid o T) (ht : t ∈ T) : Laws o n t := by
  refine ⟨v.lt ht,?_,?_⟩
  · intro k hi hk
    have p := (b (.pure hk)).1
    rcases probe (n:=n) ho b ht p with ⟨_,q⟩|⟨s,e,⟨eq,l⟩,_⟩
    · exact q.trans (ite_eq_left ((lab_ord ho hk (lev_lt ho _)).mpr hi))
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

/-- One source for the three pieces of `Virt.Split`, decoding and recoloring. -/
def Origin (o : Nat) (t : Row) (x j z : Nat) : Prop :=
  (lev o t.k < j ∧ j < o ∧ x = lab o j ∧ z = x) ∨
  (j < lev o t.k ∧ Use o t.src z j ∧ t.f z = x) ∨
  (¬Use o t.src z j)

theorem move (ho : 2 ≤ o) (f : Fuel o n) (w : n ≤ B) (b : Bound o B T)
    (bs : Bound o n t.src) (_v : Valid o T) (ht : t ∈ T) (u : Use o T x j) :
    Origin o t x j (op o n t x) ∧ decode o n t (op o n t x) = x ∧
    Tint o j (op o n t x) ∧ op o n t x ≤ n*B := by
  obtain ⟨p,bx⟩ := b u
  have hn := f.two ho
  have le : B ≤ n*B := Nat.le_mul_of_pos_left _ (by omega)
  have l := lev_lt ho t.k
  rcases probe (n:=n) ho b ht p with ⟨_,q⟩|⟨s,e,⟨eq,lo⟩,q⟩
  · rw [q]; split
    · rename_i sm
      have hi := (lab_ord ho u.lt l).mp (Nat.lt_of_le_of_lt (p.ge ho) sm)
      have xn := Nat.le_of_lt (Nat.lt_trans sm (lab_lt ho f _))
      refine ⟨.inl ⟨hi,u.lt,?_,rfl⟩,?_,p,Nat.le_trans bx le⟩
      · exact (p.big ho).resolve_right (Nat.not_le_of_lt
          (Nat.lt_trans sm (lab_lt ho (Fuel.first ho) _)))
      · rw [decode,ite_eq_left xn,ite_eq_left sm]
    · rename_i ge
      have cut : 2 ≤ lab o (lev o t.k) := lab_two ho _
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
    have lt := Nat.lt_of_lt_of_le ((lab_ord ho l us.lt).mpr lo) (ps.ge ho)
    rw [q,same]
    refine ⟨.inr (.inl ⟨lo,us,eq⟩),?_,ps,Nat.le_trans sz (Nat.le_trans w le)⟩
    rw [decode,ite_eq_left sz,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt))]; exact eq
end Shift397

open Shift397 in
/-- B=n is the warm case. B=n² gives the temporarily relaxed one. -/
theorem back397 (ho : 2 ≤ o) (f : Fuel o n) (w : n ≤ B) (b : Bound o B T)
    (src : ∀ a ∈ T, Bound o n a.src) (v : Valid o T) (ht : t ∈ T) :
    Laws o n t ∧ Split o T t (lev o t.k) (prename o n (sh o t) (lab o (lev o t.k))) ∧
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
end

section -- Solve397
variable {o n k m : Nat} {T A : Tab} {t : Row} {z : Node}

/-- Relax only the top-level use bound. A rejecting head restores the
    counter budget before the remaining gates, which may still accept. -/
def Ready (o n : Nat) (T : Tab) := Bound o n T ∨
  (Bound o (n^2) T ∧ (∀ t ∈ T, Bound o n t.src) ∧ Begins (Blocked o) T)

theorem Ready.weak (a : Ready o n T) (h : 2 ≤ n) : Bound o (n^2) T := by
  rcases a with b|b
  · exact b.relax (pow_ge h (by omega))
  · exact b.1

theorem Ready.src (a : Ready o n T) : ∀ t ∈ T, Bound o n t.src := by
  rcases a with b|b
  · exact fun _ e => b.sub e
  · exact b.2.1

theorem Ready.warm (a : Ready o n (t::A)) (h : ¬Blocked o t) : Bound o n (t::A) := by
  rcases a with b|b
  · exact b
  · exact (h b.2.2.first).elim

private theorem budget (ho : 2 ≤ o) (f : Fuel o n) : n * n^2 ≤ n^n := by
  have nn : 4 ≤ n := Nat.le_trans (top_four ho) (f.large ho)
  rw [Nat.mul_comm, ←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Validity is required only at a positive height: growth to zero
    introduces an untestable continuation with unit label. -/
def Total (o : Nat) (z : Node) := z.ht ≤ o → ∀ {n}, Fuel o n → Heads z.tab →
  (0 < z.ht → Valid o z.tab) → Ready o n z.tab →
  ∃ y, n ≤ y ∧ (0 < z.ht → n^n ≤ y) ∧ Fuel o y ∧ RunG o z.ht z.tab n y

/-- After the first job we can afford a cubic bound on the restored
    table, even if entry was relaxed and the multiplier remains `n`. -/
private theorem tail (ho : 2 ≤ o) (f : Fuel o n) (w : Heads T) (v : Valid o T)
    (a : Ready o n T) (ih : ∀ u, Virt.Child o u ⟨k+1,T⟩ → Total o u) (g : Fuel o m)
    (b : n^n ≤ m) (e : ∀ t ∈ A, t ∈ T) :
    ∃ y, m ≤ y ∧ Fuel o y ∧ SweepG o k T n A m y := by
  have hn := f.two ho
  have wa := a.weak hn
  induction A generalizing m with
  | nil => exact ⟨_,Nat.le_refl _,g,.done⟩
  | cons t A next =>
    have p := e t (.head _)
    have sub := fun u (h : u ∈ A) => e u (.tail _ h)
    rcases wa.gate ho p with ok|r
    · obtain ⟨laws,split,bd,_,valid⟩ := back397 ho f (pow_ge hn (by omega)) wa a.src v p
      have edge : Virt.Child o ⟨t.k,ret o n T t⟩ ⟨k+1,T⟩ := .ret p (lev_lt ho _) ok split
      obtain ⟨x,l,big,q,h⟩ := ih _ edge (Nat.le_of_lt laws.lt) g (w.ret p o n) (fun _ => valid)
        (.inl (bd.relax (Nat.le_trans (budget ho f) b)))
      obtain ⟨y,c,d,s⟩ := next q (Nat.le_trans b l) sub
      exact ⟨y,Nat.le_trans l c,d,.invoke ok laws (big (v.pos p)) h s⟩
    · have u := pow_ge (g.two ho) (show 1 ≤ n by omega)
      obtain ⟨y,l,q,s⟩ := next (g.raise ho (by omega)) (Nat.le_trans b u) sub
      exact ⟨y,Nat.le_trans u l,q,.reject r s⟩

private theorem sweep (ho : 2 ≤ o) (f : Fuel o n) (w : Heads T) (v : Valid o T)
    (a : Ready o n T) (ih : ∀ u, Virt.Child o u ⟨k+1,T⟩ → Total o u) :
    ∃ m, n^n ≤ m ∧ Fuel o m ∧ SweepG o k T n T n m := by
  have hn := f.two ho
  cases T with
  | nil => cases w.front
  | cons t A =>
    have p : t ∈ t::A := .head _
    have sub : ∀ u ∈ A, u ∈ t::A := fun _ e => .tail _ e
    by_cases r : Blocked o t
    · obtain ⟨m,b,g,s⟩ := tail ho f w v a ih (f.raise ho (m:=n) (by omega)) (Nat.le_refl _) sub
      exact ⟨m,b,g,.reject r s⟩
    have b := a.warm r
    have ok := (b.gate ho p).resolve_right r
    obtain ⟨laws,split,bd,src,valid⟩ := back397 ho f (Nat.le_refl _) b a.src v p
    have edge : Virt.Child o ⟨t.k,ret o n (t::A) t⟩ ⟨k+1,t::A⟩ := .ret p (lev_lt ho _) ok split
    have ready : Ready o n (ret o n (t::A) t) :=
      .inr ⟨by rw [Nat.pow_two]; exact bd,src,coldHead hn ok w.front.first⟩
    obtain ⟨x,_,big,g,h⟩ := ih _ edge (Nat.le_of_lt laws.lt) f (w.ret p o n) (fun _ => valid) ready
    have bx := big (v.pos p)
    obtain ⟨m,u,q,s⟩ := tail ho f w v a ih g bx sub
    exact ⟨m,Nat.le_trans bx u,q,.invoke ok laws bx h s⟩

/-- Structural induction on accessibility. -/
theorem solve (ho : 2 ≤ o) (g : Virt.Good o z) : Total o z := by
  induction g with
  | intro z _ ih =>
    rcases z with ⟨(_|k),T⟩
    · intro _ n f _ _ _
      exact ⟨_,pow_ge (f.two ho) (by omega),fun p => (Nat.lt_irrefl 0 p).elim,
        f.raise ho (by omega),.zero⟩
    intro hz n f w v a
    have hk : k+1 ≤ o := hz
    have valid := v (Nat.zero_lt_succ _)
    obtain ⟨m,b,u,s⟩ := sweep ho f w valid a ih
    have hn := f.two ho
    have l := Nat.le_trans (pow_ge hn (show 1 ≤ n by omega)) b
    have warm : Bound o m T := (a.weak hn).relax
      (Nat.le_trans (Nat.pow_le_pow_right (by omega) hn) b)
    obtain ⟨y,e,_,q,r⟩ := ih _ .grow (show k ≤ o by omega) u (w.grow k)
      (fun p => valid.grow p hk) (.inl (warm.grow k))
    exact ⟨_,Nat.le_trans l e,fun _ => Nat.le_trans b e,q,.next s r⟩
end

section
variable {o a O : Nat}

/-- The starting counter already exceeds every label, so the first growth
    is warm and no separate startup argument is needed. -/
theorem round (ho : 2 ≤ o) : ∃ y, E o o ≤ y ∧ RunG o o [] (E o o) y := by
  cases o with
  | zero => contradiction
  | succ k =>
    have g : Virt.Good (k+1) ⟨k,put k []⟩ :=
      (Virt.root_good (k+1) (k+1)).inv (.grow (T:=[]) (h:=k))
    obtain ⟨y,b,_,_,r⟩ := solve ho g (show k ≤ k+1 by omega) (Fuel.first ho) (Heads.start k)
      (fun p => (Valid.empty (k+1)).grow p (by omega)) (.inl ((Bound.empty ho).grow k))
    exact ⟨y,b,.next .done r⟩

noncomputable section
open scoped Classical

/-- The numerical round of the counter ladder. -/
def R (o : Nat) := if r : ∃ y, RunG o o [] (E o o) y then r.choose else o

theorem R_spec (ho : 2 ≤ o) : RunG o o [] (E o o) (R o) := by
  obtain ⟨y,_,r⟩ := round ho
  have q := Exists.intro (p:=RunG o o [] (E o o)) y r
  rw [R,dite_eq_left q]; exact q.choose_spec

theorem crossTower (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) : 2*Schedule.V a+2 ≤ R O := by
  have pos : 2 ≤ O := by omega
  have start : O ≤ E O O := pow_ge pos (ep_pos pos O)
  exact cross ha ho start (R_spec pos)

/-- `T397.ifCross` with an inequality at the first step. -/
theorem ifCross {S : Nat → Nat} (start : 200 ≤ S 2)
    (h : ∀ {a O : Nat}, 2 ≤ a → 2*a+2 ≤ O → 2*Schedule.V a+2 ≤ S O) :
    Loader.number < T397.chain S 16 := by
  have e (j : Nat) : 2*T397.lower (j+1)+2 ≤ T397.chain S (j+1) := by
    induction j with
    | zero => exact start
    | succ j ih => exact h (T397.lower_two (j+1)) ih
  have b := e 15
  change 2*T397.lower 16+2 ≤ T397.chain S 16 at b
  exact Nat.lt_trans T397.sufficient.2 (by omega)

end
end

#print axioms round
#print axioms crossTower
end BBZ.DOne.Tow
