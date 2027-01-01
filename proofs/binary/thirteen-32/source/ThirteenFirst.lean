-- maxilism | CC BY 4.0
import EvenOuter
import BitOuter

namespace Thirteen
open TLM TLM.Guard TLM.Mirror TLM.Link.Triad F17.Track
set_option autoImplicit false
set_option maxHeartbeats 800000

def shadow : Mirror.Word := stair 11 ++ [6,11]

theorem legal : Legal shadow := by
  change LegalAt 0 (stair 11 ++ [6,11])
  rw [legalAt_append, stairLen, legalAt_cons, legalAt_cons]
  refine ⟨Link.Rail.legalStair _, by decide, by decide, ?_⟩
  intro a x b eq
  have h := congrArg List.length eq
  simp at h; omega

theorem widths : vals 0 shadow = List.replicate 11 1 ++ [5,1] := by decide

theorem links : Outer.Links 12 12 shadow := by
  rw [show shadow = [-1,0,1,2,3,4,5,6,7,8,9,6,11] by decide]
  simp only [Outer.Links, Outer.Low, Outer.Bound, List.headD]
  repeat' constructor
  all_goals omega

theorem first {e : List E} {n : Nat} (d : Drains shadow e n) : ∃ b l, e=.Z b::l := by
  obtain ⟨_,l,_,_,_,eq,_⟩ :=
    Outer.forward (h:=12) d (by decide) (by decide) legal (by decide) links
  exact ⟨_,l,eq⟩

#print axioms legal
#print axioms widths
#print axioms first

end Thirteen
