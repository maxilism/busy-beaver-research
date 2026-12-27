-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Raw397
import SReal
import SFinish
import RestrictedWitness
/- The bit count and a sufficient numerical bound for the comparison. -/
set_option autoImplicit false
namespace BBZ.DOne.T397
open BBZ.Head BBZ.Beta

theorem exactBits : (Audit.bits bits).length = 397 ∧
    Audit.decode 397 (Audit.bits bits) = some (program, []) ∧ size program = 397 ∧
    closedAt 0 program = true := by
  have b : (Audit.bits bits).length = 397 := by rw [Audit.bits,List.length_map,source.2.1]
  have l : size program = 397 := by rw [← Audit.encode_length,source.1]; exact b
  have u := Audit.decode_encode program 397 [] (Nat.le_of_eq l)
  rw [List.append_nil,source.1] at u
  exact ⟨b,u,l,source.2.2⟩

/-- After the first round a starting bound of 99 suffices. -/
noncomputable def lower : Nat → Nat
  | 0 => 2
  | 1 => 99
  | j+2 => Schedule.V (lower (j+1))

theorem lower_two (j : Nat) : 2 ≤ lower j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j h =>
    cases j with
    | zero => change 2 ≤ 99; decide
    | succ j => exact (Schedule.spec h).2.1.two h

theorem sufficient : Loader.Returns Loader.number ∧ Loader.number < lower 16 := by
  apply Sched.sixteen restricted
  · exact Nat.le_refl _
  intro j l _
  cases j with
  | zero => contradiction
  | succ j => exact Sched.supports (lower_two (j+1))

def chain (R : Nat → Nat) : Nat → Nat
 | 0 => 2
 | j+1 => R (chain R j)

/-- The uniform gap used by Rev.cross and T397.exceeds. -/
theorem ifCross {R : Nat → Nat} (start : R 2 = 256)
    (cross : ∀ {a O : Nat}, 2 ≤ a → 2*a+2 ≤ O → 2*Schedule.V a+2 ≤ R O) :
    Loader.number < chain R 16 := by
  have e (j : Nat) : 2*lower (j+1)+2 ≤ chain R (j+1) := by
    induction j with
    | zero => change 2*99+2 ≤ R 2; rw [start]; decide
    | succ j ih => exact cross (lower_two (j+1)) ih
  have b := e 15
  change 2*lower 16+2 ≤ chain R 16 at b
  exact Nat.lt_trans sufficient.2 (by omega)

#print axioms exactBits
#print axioms sufficient
#print axioms ifCross
end BBZ.DOne.T397
