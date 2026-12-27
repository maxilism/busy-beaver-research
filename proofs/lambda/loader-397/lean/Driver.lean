-- maxilism | CC BY 4.0 for original contributions
import Labels
import Bridge
import Values

/- Numerical labels for saved tables. The maps in each row act on labels. -/
set_option autoImplicit false
namespace BBZ.DOne.Driver

def exp (o k : Nat) := o-1-k
def birth (o k : Nat) := o^exp o k
def tag (o : Nat) (r : Row) := r.f (birth o r.k)

def matchesAt (o : Nat) (t : Row) (I x : Nat) (s : Row) : Prop :=
  t.f (tag o s) ≤ x ∧ birth o s.k > I + x - t.f (tag o s)

instance (o : Nat) (t : Row) (I x : Nat) (s : Row) : Decidable (matchesAt o t I x s) := by
  unfold matchesAt; infer_instance

def rename (o n : Nat) (t : Row) (I x : Nat) : Nat :=
  t.src.foldl (fun y s => if matchesAt o t I x s then tag o s else y)
    (if x < I then x else n*x)

def restore (o n : Nat) (T : Tab) (t s : Row) :=
  glue t.src T (rename o n t (birth o s.k))

open Labels
def Tint (o : Nat) (f : Nat → Nat) := ∀ {a x}, Tag o a x → Tag o a (f x)

/-- The counter carries exponent residue zero except at the empty root. -/
structure Fuel (o n : Nat) : Prop where
  large : o^o ≤ n
  res : Tag o 0 n

variable {o n m k l x y a b : Nat}
theorem pow_ge (h : 2 ≤ n) (l : 1 ≤ m) : n ≤ n^m := by
  simpa using Nat.pow_le_pow_right (show 0 < n by omega) l

theorem Fuel.two (h : Fuel o n) (ho : 2 ≤ o) : 2 ≤ n :=
  Nat.le_trans ho (Nat.le_trans (pow_ge ho (by omega)) h.large)

theorem Fuel.raise (h : Fuel o n) (ho : 2 ≤ o) (hm : 1 ≤ m) : Fuel o (n^m) :=
  ⟨Nat.le_trans h.large (pow_ge (h.two ho) hm), power h.res m⟩

theorem Fuel.first (ho : 2 ≤ o) : Fuel o (o^o) :=
  ⟨Nat.le_refl _,by exact ⟨by omega,1,by simp⟩⟩

theorem TagBound (ho : 2 ≤ o) (p : Tag o (exp o k) x) : birth o k ≤ x := by
  rcases p with ⟨_,u,rfl⟩
  exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)

theorem birth_lt (ho : 2 ≤ o) (h : Fuel o n) (k : Nat) : birth o k < n :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right ho (by unfold exp; omega)) h.large

theorem birth_ord (ho : 2 ≤ o) (hk : k < o) (hl : l < o) :
    birth o k < birth o l ↔ l < k := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun p => Nat.not_le_of_lt h
      (Nat.pow_le_pow_right (by omega) (by unfold exp; omega))
  · intro h; exact Nat.pow_lt_pow_right ho (by unfold exp; omega)

#print axioms birth_ord
end BBZ.DOne.Driver
