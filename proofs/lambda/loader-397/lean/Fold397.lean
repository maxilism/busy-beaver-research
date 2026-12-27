-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Pair397
/- Start a sweep at the entry counter and bind the extender after the sweep. -/
set_option autoImplicit false
namespace BBZ.DOne.T397
open BBZ.Head Driver Rev
noncomputable section

inductive Steps (o : Nat) (T : Tab) (n : Nat) : Tab → Nat → Nat → Prop where
  | nil {m} : Steps o T n [] m m
  | cons {t ts m x y} : PairOK o T n t m x → Steps o T n ts x y →
      Steps o T n (t::ts) m y

variable {o n m k x y : Nat} {T U : Tab} {e : Head.Env}

/-- The fold keeps the same table and entry numeral through all row calls. -/
theorem outer (hn : Has e 0 (Num n)) (hw : Has e 1 (Table o T))
    (l : Steps o T n U x y) : spec o U (.close row e) (Num x) (Num y) := by
  induction l with
  | nil => exact spec_nil.mpr rfl
  | cons b _ ih =>
    refine spec_cons.mpr ⟨_,?_,ih⟩
    apply lam; intro f hf
    apply lam; intro a ha
    exact b (a::f::e) (ha.here _) (lookup (j:=1) rfl hf)
      ((hn.there _).there _) ((hw.there _).there _)

/-- At height zero we return the radix and apply it to n. -/
theorem stop_ok : Val o 0 T n (n^o) := by
  intro c hc s d b
  refine hc ⟨_,?_,b⟩
  intro e R
  exact lam fun _ _ => raise (R.there _) n

/-- At positive height the inner callback is already at height k. Both
    immediate growth and the saved row use the same extender closure. -/
theorem next_ok (l : Steps o T n T n m) (v : Val o k (put k T) m y) : Val o (k+1) T n y := by
  intro c hc s d b
  refine hc ⟨_,?_,b⟩
  intro e hg he
  apply lam; intro w hw
  apply lam; intro r hr
  have W : Has (r::w::e) 1 (Table o T) := lookup (j:=1) rfl hw
  have N := hr.here (w::e)
  have sweepVal : Has (r::w::e) sweep (Num m) := ap (fold W (outer N W l)) N
  refine ap ?_ sweepVal
  apply lets
  have K := (extender_ok W ((hg.there w).there r)).here (r::w::e)
  exact ap (activate (U:=[Row.mk k T id]) (T:=T) v K)
    (grow_ok K (((he.there w).there r).there _))

#print axioms next_ok
end
end BBZ.DOne.T397
