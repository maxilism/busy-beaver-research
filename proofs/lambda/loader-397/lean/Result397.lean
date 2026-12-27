-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Shell397
import Solve397
import Read397
import Covers397
/- From the literal code to a unique normal form above the arithmetic target. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open T397 (chain)

theorem spec {o : Nat} (ho : 2 ≤ o) : o^o ≤ V o ∧ RunG o o [] o (V o) := by
  obtain ⟨y,h,p⟩ := round ho
  rw [value ho p]
  exact ⟨h,p⟩

theorem step (j : Nat) : RunG (chain V j) (chain V j) [] (chain V j) (chain V (j+1)) :=
  (spec (chain_two j)).2

end BBZ.DOne.Rev

namespace BBZ.DOne.T397
open BBZ.Head BBZ.Beta
open Rev (V)

theorem exceeds : Loader.number < chain V 16 := by
  apply ifCross Rev.two
  intro a O ha ho
  exact Rev.cross ha ho (Rev.spec (o:=O) (by omega)).2

theorem numeral397 : Has [] program (Num (chain V 16)) :=
  shell Rev.step two_ok driver_ok

theorem result397 :
    Audit.encode program = Audit.bits bits ∧ bits.length = 397 ∧
    Audit.decode 397 (Audit.bits bits) = some (program, []) ∧ size program = 397 ∧
    closedAt 0 program = true ∧ (∀ m, Loader.Returns m ↔ m = Loader.number) ∧
    Loader.number < chain V 16 ∧
    (∀ u, (Audit.Many program u ∧ Audit.redexFree u = true) ↔ u = church (chain V 16)) ∧
    (Audit.encode (church (chain V 16))).length = 5*chain V 16+6 := by
  have r := sufficient.1
  exact ⟨source.1,source.2.1,exactBits.2.1,exactBits.2.2.1,source.2.2,
    fun m => ⟨fun p => p.unique r,fun p => p ▸ r⟩,exceeds,exact_normal numeral397⟩

#print axioms exceeds
#print axioms result397
end BBZ.DOne.T397
