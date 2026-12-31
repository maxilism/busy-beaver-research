-- maxilism | CC BY 4.0 for original contributions
import Witness
import TenSpec
namespace LaverStacks

theorem tenWitness : Witness Ten.M ten Ten.cfg :=
  ⟨ten_valid, by decide, Ten.boot, Ten.spec⟩

theorem ten_criterion : (∃ k, TM.Halts Ten.M k) ↔ ∃ n, Wins ordinary ten n :=
  tenWitness.iff ordinary

end LaverStacks

#print axioms LaverStacks.tenWitness
#print axioms LaverStacks.ten_criterion
