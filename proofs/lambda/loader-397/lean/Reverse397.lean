-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Schedule
/- Height k carries level o-1-k with label o^k for k < o. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver

def lev (o k : Nat) := o-1-k

def shade (o : Nat) : Tab → Tab
  | [] => []
  | Row.mk k T f :: U => Row.mk (lev o k) (shade o T) f :: shade o U
termination_by T => sizeOf T

def sh (o : Nat) (t : Row) : Row := .mk (lev o t.k) (shade o t.src) t.f

section
variable {o k n N h m y : Nat} {T U : Tab} {t : Row} {u : Nat → Nat}
@[simp] theorem shade_nil : shade o [] = [] := by rw [shade]
@[simp] theorem shade_cons : shade o (t::T) = sh o t :: shade o T := by cases t; rw [shade]; rfl
@[simp] theorem sh_src : (sh o t).src = shade o t.src := rfl
@[simp] theorem sh_f : (sh o t).f = t.f := rfl
@[simp] theorem sh_k : (sh o t).k = lev o t.k := rfl

theorem shade_map (o : Nat) (T : Tab) : shade o T = T.map (sh o) := by induction T <;> simp [*]
theorem submem (o : Nat) (b : t ∈ T) : sh o t ∈ shade o T := by rw [shade_map]; exact List.mem_map_of_mem b
@[simp] theorem shade_append : shade o (T++U) = shade o T ++ shade o U := by simp only [shade_map,List.map_append]
@[simp] theorem shade_put : shade o (put k T) = put (lev o k) (shade o T) := by simp [put]; rfl
@[simp] theorem shade_shift : shade o (T.map (Row.shift u)) = (shade o T).map (Row.shift u) := by
  induction T with
  | nil => simp
  | cons t T ih => simp [ih]; rfl
@[simp] theorem shade_glue : shade o (glue T U u) = glue (shade o T) (shade o U) u := by simp [glue]

def ret (o n : Nat) (T : Tab) (t : Row) := glue t.src T (rename o n (sh o t) (birth o (lev o t.k)))
@[simp] theorem shade_ret : shade o (ret o n T t) = restore o n (shade o T) (sh o t) (sh o t) := by
  unfold ret; rw [shade_glue]; rfl

end

/-- Record the two local facts used in the comparison at each invocation. -/
structure Laws (o n : Nat) (t : Row) : Prop where
  lt : t.k < o
  higher : ∀ {j}, lev o t.k < j → j < o →
    rename o n (sh o t) (birth o (lev o t.k)) (birth o j) = birth o j
  undo : ∀ {s}, s ∈ t.src → lev o s.k < lev o t.k →
    rename o n (sh o t) (birth o (lev o t.k)) (t.f (tag o (sh o s))) = tag o (sh o s)

mutual
  inductive RunG (o : Nat) : Nat → Tab → Nat → Nat → Prop where
    | zero {T n} : RunG o 0 T n (n^o)
    | next {k T n m y} : SweepG o k T n T n m →
        RunG o k (put k T) m y → RunG o (k+1) T n y
  inductive SweepG (o : Nat) : Nat → Tab → Nat → Tab → Nat → Nat → Prop where
    | done {k T n m} : SweepG o k T n [] m m
    | reject {k T n m t js y} : 2 * birth o (lev o t.k) ≤ t.f (birth o (lev o t.k)) →
        SweepG o k T n js (m^n) y → SweepG o k T n (t::js) m y
    | invoke {k T n m t js z y} : t.f (birth o (lev o t.k)) = birth o (lev o t.k) →
        Laws o n t → m^m ≤ z → RunG o t.k (ret o n T t) m z →
        SweepG o k T n js z y → SweepG o k T n (t::js) m y
end

theorem lev_lt {o : Nat} (h : 2 ≤ o) (k : Nat) : lev o k < o := by unfold lev; omega
theorem birth_lev {o k : Nat} (h : k < o) : birth o (lev o k) = o^k := by
  unfold birth exp lev; congr 1; omega
end BBZ.DOne.Rev
