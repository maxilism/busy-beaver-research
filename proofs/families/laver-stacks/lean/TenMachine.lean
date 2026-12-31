-- maxilism | CC BY 4.0 for original contributions
import TM
import StackBase
/- 10-state 3-symbol machine, in the ordered-stack family of hzyhhzy.
   Tape segments here are written in ordinary left-to-right order. -/
namespace Ten
open TM LaverStacks

abbrev A : Nat := 0
abbrev B : Nat := 1
abbrev C : Nat := 2
abbrev D : Nat := 3
abbrev E : Nat := 4
abbrev F : Nat := 5
abbrev G : Nat := 6
abbrev H : Nat := 7
abbrev I : Nat := 8
abbrev J : Nat := 9

/-- The initial state is A. The only halting entry is `B0`. -/
def M (q x : Nat) : Cmd :=
  match q with
  | 0 => match x with | 0 => (2,true,F) | 1 => (2,false,A) | _ => (1,false,A)
  | 1 => match x with | 0 => (1,true,Z) | 1 => (2,true,B)  | _ => (0,false,A)
  | 2 => match x with | 0 => (0,false,D)| 1 => (0,false,A) | _ => (1,true,C)
  | 3 => match x with | 0 => (0,true,J) | 1 => (2,false,D) | _ => (1,false,D)
  | 4 => match x with | 0 => (1,true,D) | 1 => (2,true,H)  | _ => (0,true,E)
  | 5 => match x with | 0 => (2,true,I) | 1 => (2,true,F)  | _ => (2,false,G)
  | 6 => match x with | 0 => (2,true,C) | 1 => (2,true,G)  | _ => (1,true,G)
  | 7 => match x with | 0 => (0,false,J)| 1 => (2,true,H)  | _ => (1,true,B)
  | 8 => match x with | 0 => (1,false,G)| 1 => (2,false,B) | _ => (1,true,E)
  | _ => match x with | 0 => (2,true,I) | 1 => (0,true,E)  | _ => (1,false,J)

abbrev ones (n : Nat) := List.replicate n (1 : Nat)
abbrev twos (n : Nat) := List.replicate n (2 : Nat)

def word (N : Nat) : Stack → W
  | [] => ones (N-2)
  | a::t => ones (N-a) ++ 2 :: word a t

def digit (x : Nat) : Nat := if x = 1 then 2 else 1

def flip (w : W) : W := w.map digit

def Good (w : W) : Prop := ∀ x ∈ w, x = 1 ∨ x = 2

abbrev l (q : Nat) (ls rs : W) := lcut q ls rs
abbrev r (q : Nat) (ls rs : W) := rcut q ls rs

def cfg (N : Nat) (t : Stack) : Cfg := r E [] (word N t)

theorem rzero (q : Nat) (rs : W) : r q [0] rs = r q [] rs := rfl
theorem lzero (q : Nat) (ls : W) : l q ls [0] = l q ls [] := rfl

theorem stepA0 (ls rs : W) : Later M (r A ls (0 :: rs)) (r F (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepA0r (ls : W) : Later M (r A ls []) (r F (ls ++ [2]) []) :=
  rr0' ls (by decide) rfl

theorem stepA0' (ls rs : W) : Later M (l A (ls ++ [0]) rs) (r F (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepA0l (rs : W) : Later M (l A [] rs) (r F [2] rs) :=
  lr0' rs (by decide) rfl

theorem stepA1 (ls rs : W) : Later M (r A ls (1 :: rs)) (l A ls (2 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepA1' (ls rs : W) : Later M (l A (ls ++ [1]) rs) (l A ls (2 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepA2 (ls rs : W) : Later M (r A ls (2 :: rs)) (l A ls (1 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepA2' (ls rs : W) : Later M (l A (ls ++ [2]) rs) (l A ls (1 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepB0 (ls rs : W) : Later M (r B ls (0 :: rs)) (r Z (ls ++ [1]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepB0r (ls : W) : Later M (r B ls []) (r Z (ls ++ [1]) []) :=
  rr0' ls (by decide) rfl

theorem stepB0' (ls rs : W) : Later M (l B (ls ++ [0]) rs) (r Z (ls ++ [1]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepB0l (rs : W) : Later M (l B [] rs) (r Z [1] rs) :=
  lr0' rs (by decide) rfl

theorem stepB1 (ls rs : W) : Later M (r B ls (1 :: rs)) (r B (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepB1' (ls rs : W) : Later M (l B (ls ++ [1]) rs) (r B (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepB2 (ls rs : W) : Later M (r B ls (2 :: rs)) (l A ls (0 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepB2' (ls rs : W) : Later M (l B (ls ++ [2]) rs) (l A ls (0 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepC0 (ls rs : W) : Later M (r C ls (0 :: rs)) (l D ls (0 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepC0r (ls : W) : Later M (r C ls []) (l D ls [0]) :=
  rl0' ls (by decide) rfl

theorem stepC0' (ls rs : W) : Later M (l C (ls ++ [0]) rs) (l D ls (0 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepC0l (rs : W) : Later M (l C [] rs) (l D [] (0 :: rs)) :=
  ll0' rs (by decide) rfl

theorem stepC1 (ls rs : W) : Later M (r C ls (1 :: rs)) (l A ls (0 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepC1' (ls rs : W) : Later M (l C (ls ++ [1]) rs) (l A ls (0 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepC2 (ls rs : W) : Later M (r C ls (2 :: rs)) (r C (ls ++ [1]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepC2' (ls rs : W) : Later M (l C (ls ++ [2]) rs) (r C (ls ++ [1]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepD0 (ls rs : W) : Later M (r D ls (0 :: rs)) (r J (ls ++ [0]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepD0r (ls : W) : Later M (r D ls []) (r J (ls ++ [0]) []) :=
  rr0' ls (by decide) rfl

theorem stepD0' (ls rs : W) : Later M (l D (ls ++ [0]) rs) (r J (ls ++ [0]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepD0l (rs : W) : Later M (l D [] rs) (r J [0] rs) :=
  lr0' rs (by decide) rfl

theorem stepD1 (ls rs : W) : Later M (r D ls (1 :: rs)) (l D ls (2 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepD1' (ls rs : W) : Later M (l D (ls ++ [1]) rs) (l D ls (2 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepD2 (ls rs : W) : Later M (r D ls (2 :: rs)) (l D ls (1 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepD2' (ls rs : W) : Later M (l D (ls ++ [2]) rs) (l D ls (1 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepE0 (ls rs : W) : Later M (r E ls (0 :: rs)) (r D (ls ++ [1]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepE0r (ls : W) : Later M (r E ls []) (r D (ls ++ [1]) []) :=
  rr0' ls (by decide) rfl

theorem stepE0' (ls rs : W) : Later M (l E (ls ++ [0]) rs) (r D (ls ++ [1]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepE0l (rs : W) : Later M (l E [] rs) (r D [1] rs) :=
  lr0' rs (by decide) rfl

theorem stepE1 (ls rs : W) : Later M (r E ls (1 :: rs)) (r H (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepE1' (ls rs : W) : Later M (l E (ls ++ [1]) rs) (r H (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepE2 (ls rs : W) : Later M (r E ls (2 :: rs)) (r E (ls ++ [0]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepE2' (ls rs : W) : Later M (l E (ls ++ [2]) rs) (r E (ls ++ [0]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepF0 (ls rs : W) : Later M (r F ls (0 :: rs)) (r I (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepF0r (ls : W) : Later M (r F ls []) (r I (ls ++ [2]) []) :=
  rr0' ls (by decide) rfl

theorem stepF0' (ls rs : W) : Later M (l F (ls ++ [0]) rs) (r I (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepF0l (rs : W) : Later M (l F [] rs) (r I [2] rs) :=
  lr0' rs (by decide) rfl

theorem stepF1 (ls rs : W) : Later M (r F ls (1 :: rs)) (r F (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepF1' (ls rs : W) : Later M (l F (ls ++ [1]) rs) (r F (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepF2 (ls rs : W) : Later M (r F ls (2 :: rs)) (l G ls (2 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepF2' (ls rs : W) : Later M (l F (ls ++ [2]) rs) (l G ls (2 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepG0 (ls rs : W) : Later M (r G ls (0 :: rs)) (r C (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepG0r (ls : W) : Later M (r G ls []) (r C (ls ++ [2]) []) :=
  rr0' ls (by decide) rfl

theorem stepG0' (ls rs : W) : Later M (l G (ls ++ [0]) rs) (r C (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepG0l (rs : W) : Later M (l G [] rs) (r C [2] rs) :=
  lr0' rs (by decide) rfl

theorem stepG1 (ls rs : W) : Later M (r G ls (1 :: rs)) (r G (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepG1' (ls rs : W) : Later M (l G (ls ++ [1]) rs) (r G (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepG2 (ls rs : W) : Later M (r G ls (2 :: rs)) (r G (ls ++ [1]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepG2' (ls rs : W) : Later M (l G (ls ++ [2]) rs) (r G (ls ++ [1]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepH0 (ls rs : W) : Later M (r H ls (0 :: rs)) (l J ls (0 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepH0r (ls : W) : Later M (r H ls []) (l J ls [0]) :=
  rl0' ls (by decide) rfl

theorem stepH0' (ls rs : W) : Later M (l H (ls ++ [0]) rs) (l J ls (0 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepH0l (rs : W) : Later M (l H [] rs) (l J [] (0 :: rs)) :=
  ll0' rs (by decide) rfl

theorem stepH1 (ls rs : W) : Later M (r H ls (1 :: rs)) (r H (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepH1' (ls rs : W) : Later M (l H (ls ++ [1]) rs) (r H (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepH2 (ls rs : W) : Later M (r H ls (2 :: rs)) (r B (ls ++ [1]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepH2' (ls rs : W) : Later M (l H (ls ++ [2]) rs) (r B (ls ++ [1]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepI0 (ls rs : W) : Later M (r I ls (0 :: rs)) (l G ls (1 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepI0r (ls : W) : Later M (r I ls []) (l G ls [1]) :=
  rl0' ls (by decide) rfl

theorem stepI0' (ls rs : W) : Later M (l I (ls ++ [0]) rs) (l G ls (1 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepI0l (rs : W) : Later M (l I [] rs) (l G [] (1 :: rs)) :=
  ll0' rs (by decide) rfl

theorem stepI1 (ls rs : W) : Later M (r I ls (1 :: rs)) (l B ls (2 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepI1' (ls rs : W) : Later M (l I (ls ++ [1]) rs) (l B ls (2 :: rs)) :=
  ll' ls rs (by decide) rfl

theorem stepI2 (ls rs : W) : Later M (r I ls (2 :: rs)) (r E (ls ++ [1]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepI2' (ls rs : W) : Later M (l I (ls ++ [2]) rs) (r E (ls ++ [1]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepJ0 (ls rs : W) : Later M (r J ls (0 :: rs)) (r I (ls ++ [2]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepJ0r (ls : W) : Later M (r J ls []) (r I (ls ++ [2]) []) :=
  rr0' ls (by decide) rfl

theorem stepJ0' (ls rs : W) : Later M (l J (ls ++ [0]) rs) (r I (ls ++ [2]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepJ0l (rs : W) : Later M (l J [] rs) (r I [2] rs) :=
  lr0' rs (by decide) rfl

theorem stepJ1 (ls rs : W) : Later M (r J ls (1 :: rs)) (r E (ls ++ [0]) rs) :=
  rr' ls rs (by decide) rfl

theorem stepJ1' (ls rs : W) : Later M (l J (ls ++ [1]) rs) (r E (ls ++ [0]) rs) :=
  lr' ls rs (by decide) rfl

theorem stepJ2 (ls rs : W) : Later M (r J ls (2 :: rs)) (l J ls (1 :: rs)) :=
  rl' ls rs (by decide) rfl

theorem stepJ2' (ls rs : W) : Later M (l J (ls ++ [2]) rs) (l J ls (1 :: rs)) :=
  ll' ls rs (by decide) rfl

end Ten

#print axioms Ten.rzero
#print axioms Ten.lzero
#print axioms Ten.stepA0
#print axioms Ten.stepA0r
#print axioms Ten.stepA0'
#print axioms Ten.stepA0l
#print axioms Ten.stepA1
#print axioms Ten.stepA1'
#print axioms Ten.stepA2
#print axioms Ten.stepA2'
#print axioms Ten.stepB0
#print axioms Ten.stepB0r
#print axioms Ten.stepB0'
#print axioms Ten.stepB0l
#print axioms Ten.stepB1
#print axioms Ten.stepB1'
#print axioms Ten.stepB2
#print axioms Ten.stepB2'
#print axioms Ten.stepC0
#print axioms Ten.stepC0r
#print axioms Ten.stepC0'
#print axioms Ten.stepC0l
#print axioms Ten.stepC1
#print axioms Ten.stepC1'
#print axioms Ten.stepC2
#print axioms Ten.stepC2'
#print axioms Ten.stepD0
#print axioms Ten.stepD0r
#print axioms Ten.stepD0'
#print axioms Ten.stepD0l
#print axioms Ten.stepD1
#print axioms Ten.stepD1'
#print axioms Ten.stepD2
#print axioms Ten.stepD2'
#print axioms Ten.stepE0
#print axioms Ten.stepE0r
#print axioms Ten.stepE0'
#print axioms Ten.stepE0l
#print axioms Ten.stepE1
#print axioms Ten.stepE1'
#print axioms Ten.stepE2
#print axioms Ten.stepE2'
#print axioms Ten.stepF0
#print axioms Ten.stepF0r
#print axioms Ten.stepF0'
#print axioms Ten.stepF0l
#print axioms Ten.stepF1
#print axioms Ten.stepF1'
#print axioms Ten.stepF2
#print axioms Ten.stepF2'
#print axioms Ten.stepG0
#print axioms Ten.stepG0r
#print axioms Ten.stepG0'
#print axioms Ten.stepG0l
#print axioms Ten.stepG1
#print axioms Ten.stepG1'
#print axioms Ten.stepG2
#print axioms Ten.stepG2'
#print axioms Ten.stepH0
#print axioms Ten.stepH0r
#print axioms Ten.stepH0'
#print axioms Ten.stepH0l
#print axioms Ten.stepH1
#print axioms Ten.stepH1'
#print axioms Ten.stepH2
#print axioms Ten.stepH2'
#print axioms Ten.stepI0
#print axioms Ten.stepI0r
#print axioms Ten.stepI0'
#print axioms Ten.stepI0l
#print axioms Ten.stepI1
#print axioms Ten.stepI1'
#print axioms Ten.stepI2
#print axioms Ten.stepI2'
#print axioms Ten.stepJ0
#print axioms Ten.stepJ0r
#print axioms Ten.stepJ0'
#print axioms Ten.stepJ0l
#print axioms Ten.stepJ1
#print axioms Ten.stepJ1'
#print axioms Ten.stepJ2
#print axioms Ten.stepJ2'
