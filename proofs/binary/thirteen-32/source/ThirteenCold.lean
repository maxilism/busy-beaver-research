-- maxilism | CC BY 4.0
import ThirteenPhysical
namespace Thirteen
open Deep.Seed SafeL
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def part1 := R 8
  ([1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,0,1,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,1,0,1,0,1,1,0,1,0,1,1,0,1,0,1,1,0,1,0,1] ++ List.replicate 2 0)
  (List.replicate 69 0)

private def part2 := R 26
  [1,0,1,0,1,0,1,0,0,1,0,1,0,1,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,1,0,1,0,0,0,1,0,1,0,1,0,1,0,1,0,1]
  ([0,1,1,0,0,1,0,1,0,1] ++ List.replicate 57 0)

private theorem firstPart : Reach physical 816 (cold 4 121) part1 := verified rfl
private theorem secondPart : Reach physical 816 part1 part2 := verified rfl

def debris : Band := [0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,1,0,1,0,0,0,1,0,1,0,1,0,1,0,1,0,1]
def left : Band := 0 :: debris
theorem startup : Reach physical 2448 (cold 4 121)
    (L 22 ((enc (fields (List.replicate 13 1 ++ [5,1]))).reverse ++ left) O) :=
  (firstPart.join secondPart).join (verified (n:=816) rfl)
#print axioms startup
end Thirteen
