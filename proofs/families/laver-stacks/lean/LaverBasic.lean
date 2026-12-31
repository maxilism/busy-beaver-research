-- maxilism | CC BY 4.0 for original contributions
import StackBase

namespace LaverStacks

def Last {N : Nat} (t : Table N) : Prop := ∀ a, 1 ≤ a → a ≤ N → t.op a N = N

def v : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,a => if 2^(n+1) ∣ a then n+1 else v n a

def F (T : Family) (n a r : Nat) := v n ((T n).op a (2^r))

end LaverStacks
