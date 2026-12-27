-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Reverse397
import GhostMove
/- Weak bounds and saved maps for the reverse sweep, including the first shift. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver Labels
open Ghost (Use)
variable {o j k x y B n : Nat} {T : Tab} {s t : Row} {u : Nat → Nat}

/-- Reserve residue zero for the unit at level o-1 and fuels at level zero. -/
def Tint (o j x : Nat) := j < o ∧
  ((Tag o (exp o j) x ∧ (exp o j = 0 → x = 1)) ∨ (j = 0 ∧ Fuel o x))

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

theorem Tint.born (l : j < o) : Tint o j (birth o j) :=
  ⟨l,.inl ⟨Tag.born (by unfold exp; omega),fun h => by rw [birth,h,Nat.pow_zero]⟩⟩

theorem Tint.unique (p : Tint o j x) (ho : 2 ≤ o) (q : Tint o k x) : j = k := by
  rcases p with ⟨lj,⟨pj,hj⟩|⟨rfl,fj⟩⟩ <;> rcases q with ⟨lk,⟨pk,hk⟩|⟨rfl,fk⟩⟩
  · have e := pj.unique ho pk; unfold exp at e; omega
  · have e := hj (pj.unique ho fk.res); have := fk.two ho; omega
  · have e := hk (pk.unique ho fj.res); have := fj.two ho; omega
  · rfl

theorem Tint.ge (p : Tint o j x) (ho : 2 ≤ o) : birth o j ≤ x := by
  rcases p.2 with ⟨h,_⟩|⟨_,f⟩
  · exact TagBound ho h
  · exact Nat.le_of_lt (birth_lt ho f _)

theorem Tint.big (p : Tint o j x) (ho : 2 ≤ o) : x = birth o j ∨ o^o ≤ x := by
  rcases p.2 with ⟨⟨_,m,rfl⟩,_⟩|⟨_,f⟩
  · cases m with
    | zero => left; simp [birth]
    | succ m => right; exact Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ]; omega)
  · exact .inr f.large

theorem Tint.fresh (p : Tint o j x) (_ho : 2 ≤ o) (f : Fuel o n) (hx : 2 ≤ x) :
    Tint o j (n*x) := by
  refine ⟨p.1,?_⟩
  rcases p.2 with ⟨t,m⟩|⟨z,g⟩
  · exact .inl ⟨Labels.fresh t f.res,fun h => by have := m h; omega⟩
  · exact .inr ⟨z,⟨Nat.le_trans f.large (Nat.le_mul_of_pos_right n (by omega)),Labels.fresh g.res f.res⟩⟩

theorem useTag (ho : 2 ≤ o) (e : s ∈ T) : Use o T (tag o (sh o s)) (lev o s.k) :=
  Use.image (t:=s) e (.pure (lev_lt ho _))

theorem Bound.relax (b : Bound o B T) (h : B ≤ n) : Bound o n T :=
  fun _ _ e => ⟨(b e).1,Nat.le_trans (b e).2 h⟩

theorem Bound.sub (b : Bound o B T) (e : t ∈ T) : Bound o B t.src := fun _ _ p => b (.sub e p)

theorem Bound.empty (ho : 2 ≤ o) : Bound o (o^o) [] := by
  intro x j e
  cases e with
  | pure l => exact ⟨.born l,Nat.le_of_lt (birth_lt ho (Fuel.first ho) j)⟩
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
    t.f (birth o (lev o t.k)) = birth o (lev o t.k) ∨
    2 * birth o (lev o t.k) ≤ t.f (birth o (lev o t.k)) := by
  rcases (b (useTag ho e)).1.big ho with h|h
  · exact .inl h
  right
  refine Nat.le_trans ?_ h
  calc
    _ ≤ o * birth o (lev o t.k) := Nat.mul_le_mul_right _ ho
    _ = o ^ (exp o (lev o t.k) + 1) := by rw [birth,Nat.pow_succ,Nat.mul_comm]
    _ ≤ o^o := Nat.pow_le_pow_right (by omega) (by unfold exp; omega)

theorem Bound.iff_hit (b : Bound o B T) (ho : 2 ≤ o) (ht : t ∈ T) (p : Tint o j x)
    (e : s ∈ t.src) : matchesAt o (sh o t) (birth o (lev o t.k)) x (sh o s) ↔
    t.f (tag o (sh o s)) = x ∧ lev o s.k < lev o t.k := by
  have q := (b (.image ht (useTag ho e))).1
  have ge := q.ge ho
  simp only [matchesAt,sh_f,sh_k]
  have eq := birth_ord ho (lev_lt ho t.k) (lev_lt ho s.k)
  rcases p.2 with ⟨px,_⟩|⟨_,⟨_,px⟩⟩ <;> rcases q.2 with ⟨py,_⟩|⟨_,⟨_,py⟩⟩ <;>
    rw [hit ho px py ge,gt_iff_lt,eq]

#print axioms Bound.iff_hit
#print axioms Bound.gate
#print axioms Valid.glue
end BBZ.DOne.Rev
