/- G45 physical halt suffix. Original work, maxilism, CC BY 4.0.
   All instructions used here move right; the unvisited right half is the
   input stream. A successful scanner returns (#moves, #ones written).
   The mark just LEFT of the start head is never touched. -/
import Std
namespace ExitClock
inductive Q where | E | P | O | M | N | Z
open Q

def edge : Q → Bool → Option (Q × Nat)
  | E,false => some (P,0)
  | P,true => some (O,0)
  | O,true => some (M,1)
  | M,true => some (N,0)
  | N,true => some (O,1)
  | N,false => some (Z,1)
  | _,_ => none

def scan : List Bool → Q → Option (Nat × Nat)
  | [], Z => some (0,0)
  | [], _ => none
  | b::bs, q => do
    let (s,v) ← edge q b
    let (k,n) ← scan bs s
    return (k+1,n+v)

def tailword : Nat → List Bool
  | 0 => [true,true,false]
  | j+1 => true::true::true::tailword j

theorem shape (j : Nat) : tailword j = List.replicate (3*j+2) true ++ [false] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tailword,ih]; rw [show 3*(j+1)+2 = (3*j+2)+3 by omega]; rfl

theorem cycles (j : Nat) : scan (tailword j) O = some (3*j+3,2*j+2) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [tailword,scan,edge,ih,Nat.mul_succ,Nat.add_assoc]

theorem exactExit (j : Nat) :
    scan (false :: List.replicate (3*j+3) true ++ [false]) E = some (3*j+5,2*j+2) := by
  change scan (false::true::(List.replicate (3*j+2) true ++ [false])) E = _
  rw [← shape]; simp [scan,edge,cycles,Nat.add_assoc]

-- b moves to a finite prefix with p marks. u more moves reach EX.
-- One move adds at most one mark, so at EX (B+1) <= p+u.
theorem physicalFloor (b p u j : Nat) (hp : p ≤ b) (h : 3*j+4 ≤ p+u) :
    3*(2*j+3)+(b-p) ≤ b+u+(3*j+5) := by omega
#print axioms exactExit
#print axioms physicalFloor
end ExitClock
