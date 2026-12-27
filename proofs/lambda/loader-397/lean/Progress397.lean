-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Reverse397
/- Progress of the counter and determinism of successful runs. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {o h n m k x y : Nat} {T A : Tab} {t : Row}

theorem progress (ho : 2 ≤ o) (r : RunG o h T n y) (f : 2 ≤ n) : n ≤ y := by
  induction r using RunG.rec
    (motive_2 := fun _ _ n _ m y _ => 2 ≤ n → 2 ≤ m → m ≤ y) with
  | zero => exact pow_ge f (by omega)
  | next _ _ ih ig =>
    have h := ih f f
    exact Nat.le_trans h (ig (Nat.le_trans f h))
  | done => exact Nat.le_refl _
  | reject _ _ ih =>
    rename_i b a
    have h := pow_ge a (Nat.le_trans (by decide : 1 ≤ 2) b)
    exact Nat.le_trans h (ih b (Nat.le_trans a h))
  | invoke _ _ _ _ _ ih ig =>
    rename_i b a
    exact Nat.le_trans (ih a) (ig b (Nat.le_trans a (ih a)))

theorem advance (ho : 2 ≤ o) (s : SweepG o k T n A m y) (f : 2 ≤ n) (g : 2 ≤ m) : m ≤ y := by
  induction A generalizing m with
  | nil => cases s; exact Nat.le_refl _
  | cons t A ih =>
    cases s with
    | reject _ a =>
      have p := pow_ge g (show 1 ≤ n by omega)
      exact Nat.le_trans p (ih a (Nat.le_trans g p))
    | invoke _ _ _ c a =>
      have p := progress ho c g
      exact Nat.le_trans p (ih a (Nat.le_trans g p))

theorem disjoint (ho : 2 ≤ o) (eq : t.f (birth o (lev o t.k)) = birth o (lev o t.k))
    (r : 2*birth o (lev o t.k) ≤ t.f (birth o (lev o t.k))) : False := by
  have b : 0 < birth o (lev o t.k) := Nat.pow_pos (by omega)
  omega

theorem deterministic (ho : 2 ≤ o) (p : RunG o k T x y) : ∀ {z}, RunG o k T x z → y = z := by
  induction p using RunG.rec
    (motive_2 := fun k T n js m x _ => ∀ {y}, SweepG o k T n js m y → x = y) with
  | zero => intro z q; cases q; rfl
  | next _ _ ih ig =>
    intro z q; cases q with
    | next l g => cases ih l; exact ig g
  | done => rename_i z q; cases q; rfl
  | reject h _ ih =>
    rename_i z q; cases q with
    | reject _ e => exact ih e
    | invoke v _ _ _ _ => exact (disjoint ho v h).elim
  | invoke h _ _ _ _ ih ig =>
    rename_i z q; cases q with
    | reject v _ => exact (disjoint ho h v).elim
    | invoke _ _ _ a b => cases ih a; exact ig b

#print axioms progress
#print axioms advance
#print axioms deterministic
end BBZ.DOne.Rev
