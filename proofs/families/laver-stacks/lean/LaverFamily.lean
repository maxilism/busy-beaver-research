-- maxilism | CC BY 4.0 for original contributions
import StackBase

/- Ordinary finite Laver tables, positive representatives. Row recurrence as in
   hzyhhzy's ordered stack construction. No appeal to large cardinals. -/
namespace LaverStacks

private def cell (N a b : Nat) (ha : a ≤ N) (hb : b ≤ N) :
    {x : Nat // x ≤ N ∧ (a < N → a < x)} :=
  if h : a < N then
    match b with
    | 0 | 1 => ⟨a+1, by omega⟩
    | b+2 =>
      let x := cell N a (b+1) ha (by omega)
      let y := cell N x.val (a+1) x.property.1 h
      if h' : x.val < N then
        ⟨y.val, y.property.1, fun _ => Nat.lt_trans (x.property.2 h) (y.property.2 h')⟩
      else ⟨a+1, by omega⟩
  else ⟨b, by omega⟩
termination_by (N-a,b)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by omega)
  all_goals apply Prod.Lex.left; change N - x.val < N - a; have := x.property.2 h; omega

private def prod (N a b : Nat) : Nat :=
  if ha : a ≤ N then if hb : b ≤ N then (cell N a b ha hb).val else 0 else 0

private theorem useCell {N a b : Nat} (ha : a ≤ N) (hb : b ≤ N) :
    prod N a b = (cell N a b ha hb).val := by simp [prod,ha,hb]

private theorem topProd (N b : Nat) (hb : b ≤ N) : prod N N b = b := by
  rw [useCell (Nat.le_refl _) hb, cell, dite_eq_right (Nat.lt_irrefl _)]

/-- A table at any width. The ordinary Laver tables are its dyadic instances. -/
def table (N : Nat) : Table N where
  op := prod N
  top b _ hb := topProd N b hb
  first a _ ha := by
    rw [useCell (Nat.le_of_lt ha) (show 1 ≤ N by omega), cell, dite_eq_left ha]
  next a b _ ha hb hbN := by
    cases b with
    | zero => omega
    | succ b =>
      rw [useCell (Nat.le_of_lt ha) hbN, cell, dite_eq_left ha]
      let x := cell N a (b+1) (Nat.le_of_lt ha) (Nat.le_of_lt hbN)
      have hx : prod N a (b+1) = x.val := useCell (Nat.le_of_lt ha) (Nat.le_of_lt hbN)
      rw [hx]
      by_cases h : x.val < N
      · rw [useCell x.property.1 ha]
        simp only [x] at *
        simp only [dite_eq_left h]
      · have he : x.val = N := Nat.le_antisymm x.property.1 (Nat.le_of_not_gt h)
        rw [he, topProd _ _ ha]
        simp only [x] at *
        simp only [dite_eq_right h]
        rfl
  bounds a b _ ha _ hb := by
    rw [useCell (Nat.le_of_lt ha) hb]
    exact ⟨(cell N a b (Nat.le_of_lt ha) hb).property.2 ha, (cell N a b (Nat.le_of_lt ha) hb).property.1⟩

def ordinary : Family := fun n => table (2^n)

end LaverStacks
