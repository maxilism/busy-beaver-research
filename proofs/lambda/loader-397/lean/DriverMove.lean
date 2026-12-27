-- maxilism | CC BY 4.0 for original contributions
import Driver
set_option autoImplicit false
namespace BBZ.DOne.Driver

/-- Folding the actual override test selects a hit when there is one.
    With no hit it returns the initial branch. -/
theorem rename_spec (o n : Nat) (t : Row) (I x : Nat) :
    ((∀ s ∈ t.src, ¬ matchesAt o t I x s) ∧
      rename o n t I x = if x < I then x else n*x) ∨
    (∃ s ∈ t.src, matchesAt o t I x s ∧ rename o n t I x = tag o s) := by
  let g := fun y s => if matchesAt o t I x s then tag o s else y
  suffices h : ∀ (z : Tab) (y : Nat),
      ((∀ s ∈ z, ¬ matchesAt o t I x s) ∧ z.foldl g y = y) ∨
      (∃ s ∈ z, matchesAt o t I x s ∧ z.foldl g y = tag o s) from h t.src _
  intro z
  induction z with
  | nil => exact fun _ => .inl ⟨by simp,rfl⟩
  | cons s z ih =>
    intro y
    rcases ih (g y s) with ⟨none,e⟩|⟨a,m,h,w⟩
    · by_cases b : matchesAt o t I x s
      · exact .inr ⟨s,.head _,b,e.trans (ite_eq_left b)⟩
      · exact .inl ⟨by simpa using And.intro b none,e.trans (ite_eq_right b)⟩
    · exact .inr ⟨a,.tail _ m,h,w⟩

#print axioms rename_spec
end BBZ.DOne.Driver
