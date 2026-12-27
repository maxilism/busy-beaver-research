-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Two397
import End397
/- All finite reverse derivations at a given input agree. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
noncomputable section
open T397 (chain)
open scoped Classical

def V (o : Nat) := if r : ∃ y, RunG o o [] o y then r.choose else o

theorem value {o y : Nat} (ho : 2 ≤ o) (p : RunG o o [] o y) : V o = y := by
  have q := Exists.intro (p:=RunG o o [] o) y p
  rw [V, dite_eq_left q]
  exact deterministic ho q.choose_spec p

theorem two : V 2 = 256 := value (by decide) radix_two

theorem chain_two (j : Nat) : 2 ≤ chain V j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [chain, V]
    split
    · rename_i r; exact Nat.le_trans ih (progress ih r.choose_spec ih)
    · exact ih

#print axioms value
#print axioms two
#print axioms chain_two
end
end BBZ.DOne.Rev
