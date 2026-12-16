-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Eight

namespace BB
open Eight
abbrev W := List Bool
def O : W := [false]
def I : W := [true]
def U : W := [false,true]
def V : W := [true,true]
def K : W := [false,true,true]
def pow (w : W) : Nat → W
  | 0 => []
  | n+1 => pow w n ++ w
@[simp] theorem pow_zero (w : W) : pow w 0 = [] := rfl
theorem pow_succ (w : W) (n : Nat) : pow w (n+1) = pow w n ++ w := rfl
theorem pow_add (w : W) (a b : Nat) : pow w (a+b) = pow w a ++ pow w b := by
  induction b with
  | zero => simp
  | succ b ih => simp only [Nat.add_succ, pow_succ, ih, List.append_assoc]
theorem pow_front (w : W) (n : Nat) : pow w (n+1) = w ++ pow w n := by
  rw [Nat.add_comm n 1, pow_add]; rfl
def D := pow U 4
def T := pow V 2
structure Site where
  q : Q
  l : W
  r : W
  deriving DecidableEq, Repr
def F (l r : W) : Site := ⟨Q.F,l,r⟩
-- l is in reading order, and the first cell of r is under the head.
inductive Reach (bl br : Bool) : Site → Site → Prop where
  | refl (s) : Reach bl br s s
  | trans : Reach bl br s t → Reach bl br t u → Reach bl br s u
  | right (q q' : Q) (b w : Bool) (l r : W)
      (act : m3 q b = some ⟨w,true,q'⟩) :
      Reach bl br ⟨q,l,b::r⟩ ⟨q',l++[w],r⟩
  | left (q q' : Q) (b w a : Bool) (l r : W)
      (act : m3 q b = some ⟨w,false,q'⟩) :
      Reach bl br ⟨q,l++[a],b::r⟩ ⟨q',l,a::w::r⟩
  | padL (h : bl = true) (q : Q) (l r : W) :
      Reach bl br ⟨q,l,r⟩ ⟨q,false::l,r⟩
  | unpadL (h : bl = true) (q : Q) (l r : W) :
      Reach bl br ⟨q,false::l,r⟩ ⟨q,l,r⟩
  | padR (h : br = true) (q : Q) (l r : W) :
      Reach bl br ⟨q,l,r⟩ ⟨q,l,r++[false]⟩
  | unpadR (h : br = true) (q : Q) (l r : W) :
      Reach bl br ⟨q,l,r++[false]⟩ ⟨q,l,r⟩
abbrev Seg := Reach false false
abbrev Tail := Reach false true
abbrev Whole := Reach true true

def ShiftRule := Seg (F K U) (F (V++K) [])
def ReflectRule := ∀ b j : Nat, 1 ≤ b →
  Seg (F (U++pow V b++K) (O++pow U j++O++O))
      (F (V++pow U b++I) (O++pow U (j+2)))
def TurnRule := ∀ j : Nat, Seg (F (pow U 2++I) (O++pow U j++O++O)) (F (I++K) (pow U (j+2)))
def SkipRule := ∀ m : Nat, Seg (F (pow U 2++I++pow V m++K) (pow O 3)) (F (I++K) (pow U m++pow O 3++pow U 2))
def SpillRule := ∀ m : Nat, Seg (F (U++V++U++I++pow V m++K) (pow O 3)) (F (V++K) (O++pow U m++pow O 3++pow U 2))
def CloseRule := ∀ j : Nat, Seg (F (V++K) (O++pow U j++I)) (F (pow V 2++pow U j++K) [])
def ResetRule := ∀ m : Nat, 1 ≤ m → Seg (F (pow O 7++pow V 2++U++I++pow V m++K) (pow O 3))
  (F (V++pow U 5++K) (pow U (m-1)++pow O 3++pow U 2))

def PeelRule := ∀ n : Nat, Tail (F (pow U n++V++K) []) (F (V++K) (O++pow U (2*n)))
def PrepRule := ∀ a t j s : Nat, 1 ≤ a → let d := 2*t+3; let m := j+s+4
  Tail (F (pow U a++pow V d++K) (O++pow U j++O++O++pow U s))
       (F (pow U (a-1)++V++U++I++pow V m++K) (pow O 3++pow U (d-3)))
def FinishRule := ∀ a d m : Nat, 4 ≤ a → 3 ≤ d →
  Tail (F (pow U (a-1)++V++U++I++pow V m++K) (pow O 3++pow U (d-3)))
       (F (pow U (a-4)++T++pow U (m+4)++pow V (d-2)++K) [])
def RaiseRule := ∀ r x : Nat, 1 ≤ r → Tail (F (D++pow T r++pow D x++V++K) [])
  (F (T++pow D (2*x+2)++pow T (r-1)++V++K) [])
def FeedbackRule := ∀ k x : Nat, 1 ≤ k →
  Whole (F (V++U++pow T k++pow D x++V++K) [])
        (F (V++U++T++pow U (2*k+8)++pow T (4*x)++V++K) [])
def HaltRule := ∀ k x : Nat, 1 ≤ k →
  Whole (F (V++U++T++pow U 2++pow T k++pow D x++V++K) [])
        (F (pow V 2++U++I++pow V (8*x+8)++K) (I++pow U (2*k-1)))
end BB
