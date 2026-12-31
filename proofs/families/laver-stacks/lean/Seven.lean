-- maxilism | CC BY 4.0 for original contributions
/- Ordered-stack simulation for the 7×4, ordinary-width controller.
   Stack algorithm, wire and machine family due to hzyhhzy
   (busy-beaver-results/multicolor-laver/ordered). -/
import SevenArith
import SevenBoot

namespace Seven
open TM LaverStacks

def cfg (N : Nat) (t : Stack) : Cfg := R A [3] (wire N t)

theorem start : Many M 3 blank (cfg 8 seven) := boot

theorem spec : Spec (Later M) (Stop M) cfg seven where
  pop N t _ _ := by
    unfold cfg
    rw [wire_pop]
    exact pop _
  single N a _ _ ha := by
    unfold cfg
    rw [wire_single N a ha]
    exact single _ _
  expand N a b t _ ha hb hba ht := by
    obtain ⟨hv,hc,hin,hout⟩ := wire_expand N a b t ha hb hba ht
    have h := expand (N-a-1) (a-b) (wire b t) hv
    rw [hc] at h
    unfold cfg
    rw [hin, hout]
    exact h
  retry N hN := by
    unfold cfg
    rw [wire_nil, wire_root]
    exact retry N hN

end Seven

#print axioms Seven.start
#print axioms Seven.spec
