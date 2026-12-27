-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import GhostMove
/- Comparing the exact numeric ghost tree across increasing radices. -/
set_option autoImplicit false
namespace BBZ.DOne.Ghost.Bump
open Driver Labels
abbrev Rel := Nat → Nat → Prop
structure Dict (o d n N : Nat) (R : Rel) : Prop where
  pure : ∀ k, k < o → R (birth o k) (birth (o+d) (k+d))
  data : ∀ {x y}, R x y → x < n ∧ y < N ∧ ∃ k, k < o ∧ Tag o (exp o k) x ∧ Tag (o+d) (exp (o+d) (k+d)) y
  same : ∀ {x y a b}, R x y → R a b → (x = a ↔ y = b)

variable {o d n N m M x y a b k i j : Nat} {R S W : Rel}

theorem Dict.up (r : Dict o d n N R) (l : n ≤ m) (u : N ≤ M) : Dict o d m M R := by
  refine ⟨r.pure,fun p => ?_,r.same⟩
  obtain ⟨e,f,z⟩ := r.data p
  exact ⟨Nat.lt_of_lt_of_le e l,Nat.lt_of_lt_of_le f u,z⟩

def InitD (o d : Nat) : Rel := fun x y => ∃ k, k < o ∧ x = birth o k ∧ y = birth (o+d) (k+d)

theorem born_eq (ho : 2 ≤ o) (l : i < o) (h : j < o) : birth o i = birth o j ↔ i = j := by
  have a := birth_ord ho l h
  have b := birth_ord ho h l
  omega

theorem init (ho : 2 ≤ o) (d : Nat) : Dict o d (o^o) ((o+d)^(o+d)) (InitD o d) := by
  have hu : 2 ≤ o+d := by omega
  refine ⟨fun k l => ⟨k,l,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨k,l,rfl,rfl⟩
    exact ⟨birth_lt ho (Fuel.first ho) _,birth_lt hu (Fuel.first hu) _,k,l,
      Tag.born (by unfold exp;omega),Tag.born (by unfold exp;omega)⟩
  · rintro _ _ _ _ ⟨i,li,rfl,rfl⟩ ⟨j,lj,rfl,rfl⟩
    rw [born_eq ho li lj,born_eq hu (by omega) (by omega)]; omega

theorem pos (ho : 2 ≤ o) (p : Tag o a x) : 0 < x := by
  obtain ⟨_,_,rfl⟩ := p; exact Nat.pow_pos (by omega)

theorem Dict.pos (r : Dict o d n N R) (ho : 2 ≤ o) (p : R x y) : 0 < x ∧ 0 < y := by
  obtain ⟨_,_,_,_,e,f⟩ := r.data p
  exact ⟨Bump.pos ho e,Bump.pos (by omega) f⟩

theorem before (ho : 2 ≤ o) (e : Tag o (exp o k) x) (l : k < o) (b : i < o) :
    x < birth o i ↔ i < k ∧ x = birth o k := by
  have u := birth_ord ho l b
  refine ⟨fun h => ⟨u.mp (Nat.lt_of_le_of_lt (TagBound ho e) h),?_⟩,by rintro ⟨a,rfl⟩;exact u.mpr a⟩
  obtain ⟨_,j,rfl⟩ := e
  cases j with
  | zero => simp [birth]
  | succ j =>
    have le : o^o ≤ o^(exp o k+o*(j+1)) :=
      Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ];omega)
    have hi := birth_lt ho (Fuel.first ho) i
    omega

def add (n N : Nat) (R S : Rel) : Rel := fun x y => S x y ∨ ∃ a b, R a b ∧ x = n*a ∧ y = N*b

theorem Dict.base (r : Dict o d n N R) (s : Dict o d n N S) (ho : 2 ≤ o) (l : i < o) (p : R x y) :
    add n N R S (if x < birth o i then x else n*x) (if y < birth (o+d) (i+d) then y else N*y) := by
  obtain ⟨_,_,k,t,e,f⟩ := r.data p
  have v := r.same p (r.pure k t)
  simp only [before ho e t l,before (o:=o+d) (i:=i+d) (by omega) f (by omega) (by omega)]
  split
  · rename_i h
    rw [ite_eq_left (by omega)]
    exact .inl (by rw [h.2,v.mp h.2]; exact s.pure k t)
  · rw [ite_eq_right (by omega)]
    exact .inr ⟨_,_,p,rfl,rfl⟩

theorem mul_bound (h : 2 ≤ n) (l : x < n) : n*x < n^n := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega : 0 < n) h)
  rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_left l (by omega)

theorem Dict.add (r : Dict o d n N R) (s : Dict o d n N S) (ho : 2 ≤ o)
    (f : Fuel o n) (g : Fuel (o+d) N) : Dict o d (n^n) (N^N) (Bump.add n N R S) := by
  have t := f.two ho
  have u := g.two (by omega)
  refine ⟨fun k h => .inl (s.pure k h),?_,?_⟩
  · rintro _ _ (p|⟨a,b,q,rfl,rfl⟩)
    · exact (s.up (pow_ge t (by omega)) (pow_ge u (by omega))).data p
    · obtain ⟨l,h,k,z,v,w⟩ := r.data q
      exact ⟨mul_bound t l,mul_bound u h,k,z,fresh v f.res,fresh w g.res⟩
  · rintro x y a b (p|⟨x,y,p,rfl,rfl⟩) (q|⟨a,b,q,rfl,rfl⟩)
    · exact s.same p q
    · obtain ⟨l,h,_⟩ := s.data p
      have i := Nat.le_mul_of_pos_right n (r.pos ho q).1
      have j := Nat.le_mul_of_pos_right N (r.pos ho q).2
      omega
    · obtain ⟨l,h,_⟩ := s.data q
      have i := Nat.le_mul_of_pos_right n (r.pos ho p).1
      have j := Nat.le_mul_of_pos_right N (r.pos ho p).2
      omega
    · rw [Nat.mul_right_inj (by omega : n ≠ 0),Nat.mul_right_inj (by omega : N ≠ 0),r.same p q]

/-- Synchronous rows. The correspondence on each saved table can differ. -/
inductive Rows (o d n N : Nat) : Rel → Tab → Tab → Prop where
  | nil {R : Rel} : Rows o d n N R [] []
  | cons {t u : Row} {T U : Tab} {R S : Rel} : t.k < o → u.k = t.k+d → Tint o t.f → Tint (o+d) u.f → Dict o d n N S →
      Rows o d n N S t.src u.src → (∀ x y, S x y → R (t.f x) (u.f y)) → Rows o d n N R T U →
      Rows o d n N R (t::T) (u::U)

variable {T U A B : Tab} {t u s v : Row}

theorem Rows.up (r : Rows o d n N R T U) (l : n ≤ m) (h : N ≤ M) : Rows o d m M R T U := by
  induction r with
  | nil => exact .nil
  | cons a b tf uf c _ f _ i j => exact .cons a b tf uf (c.up l h) i f j

theorem Rows.append (r : Rows o d n N R T U) (s : Rows o d n N R A B) :
    Rows o d n N R (T++A) (U++B) := by
  induction r with
  | nil => exact s
  | cons a b tf uf c e f _ _ j => exact .cons a b tf uf c e f (j s)

theorem Rows.grow (r : Rows o d n N R T U) (z : Dict o d n N R) (h : k < o) :
    Rows o d n N R (put k T) (put (k+d) U) :=
  r.append (.cons h rfl (fun p => p) (fun p => p) z r (fun _ _ p => p) .nil)

theorem Rows.shift {f g : Nat → Nat} (a1 : Tint o f) (a2 : Tint (o+d) g) (r : Rows o d n N R T U) (p : ∀ x y, R x y → S (f x) (g y)) :
    Rows o d n N S (T.map (Row.shift f)) (U.map (Row.shift g)) := by
  induction r with
  | nil => exact .nil
  | cons a b tf uf c e v _ _ j => exact .cons a b (fun h => a1 (tf h)) (fun h => a2 (uf h)) c e (fun x y l => p _ _ (v x y l)) (j p)
end BBZ.DOne.Ghost.Bump
