-- maxilism | CC BY 4.0
import BudPhysical
namespace Bud
open Deep.Seed SafeL
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
theorem startup : Reach physical 465 (cold 10 32)
    (L 22 ((enc (fields [1,1,1,1,3,1,1])).reverse ++ [0]) O) := verified (by rfl)
#print axioms startup
end Bud
