import Std

/-! Table 1 in canonical coordinates: A starts and B scans the checkpoint blank.
The two sides are infinite streams, not finite buffers. `left 0` is the
left neighbor, and `right 0` the right neighbor of `scan`; thus equality is
head-relative, and a universally quantified stream is a genuine tape frame.
`U0` denotes the comparison machine. Z is the post-writing halt state;
an attempted further step enters an absorbing error state `past`.
-/
namespace Raw
inductive M where | U | U0 deriving DecidableEq, Repr
inductive Q where | A | B | C | D | E | Z | past deriving DecidableEq, Repr
inductive S where | s0 | s1 | s2 | s3 | s4 deriving DecidableEq, Repr
open Q S M
inductive Dir where | L | R
open Dir

def canonicalTable (m : M) : Q → S → S × Dir × Q
  | A,s0 => (s1,L,D)
  | A,s1 => (s2,R,A)
  | A,s2 => (s2,R,C)
  | A,s3 => (s1,R,B)
  | A,s4 => (s1,R,Z)
  | B,s0 | B,s1 => (s3,L,B)
  | B,s2 => (s3,L,A)
  | B,s3 => (s1,R,B)
  | B,s4 => (s4,if m = U then R else L,D)
  | C,s0 => (s2,L,B)
  | C,s1 => (s3,R,D)
  | C,s2 => (s2,L,C)
  | C,s3 => (s0,R,C)
  | C,s4 => (s4,R,B)
  | D,s0 => (s4,R,E)
  | D,s1 => (s3,R,E)
  | D,s2 => (s0,R,C)
  | D,s3 => (s2,R,D)
  | D,s4 => (s1,R,E)
  | E,s0 => (s1,L,E)
  | E,s1 => (s0,L,C)
  | E,s2 | E,s3 => (s1,L,D)
  | E,s4 => if m = U then (s0,L,E) else (s2,R,D)
  | Z, _ | past, _ => (s0,R,past)

abbrev Side := Nat → S
def blank : Side := fun _ => s0
def cons (x : S) (p : Side) : Side
  | 0 => x
  | i+1 => p i
infixr:67 " <: " => cons
def pop (p : Side) : Side := fun i => p (i+1)
@[simp] theorem rebuild (p : Side) : p 0 <: pop p = p := by funext i; cases i <;> rfl

def rep (x : S) : Nat → Side → Side
  | 0,p => p
  | n+1,p => x <: rep x n p

theorem rep_last (x : S) (n : Nat) (p : Side) : rep x n (x <: p) = x <: rep x n p := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (cons x) ih

theorem rep_plus (x : S) (a b : Nat) (p : Side) : rep x a (rep x b p) = rep x (b+a) p := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (cons x) ih

structure Cfg where
  q : Q
  left : Side
  scan : S
  right : Side

def step (m : M) (c : Cfg) : Cfg :=
  let (x,d,q) := canonicalTable m c.q c.scan
  match d with
  | L => ⟨q,pop c.left,c.left 0,x <: c.right⟩
  | R => ⟨q,x <: c.left,c.right 0,pop c.right⟩

def run (m : M) : Nat → Cfg → Cfg
  | 0,c => c
  | n+1,c => run m n (step m c)

theorem cat (m) {a b : Nat} {c d e : Cfg} (h : run m a c = d) (g : run m b d = e) : run m (a+b) c = e := by
  suffices hh : ∀ (a : Nat) (c : Cfg), run m (a+b) c = run m b (run m a c) by rw [hh, h, g]
  intro a; induction a with
  | zero => intro c; rw [Nat.zero_add]; rfl
  | succ a ih => intro c; rw [Nat.succ_add]; exact ih (step m c)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `n` further ones on the left of the scanned 1 (or 0 on entry). -/
theorem sweepOnes (m) (n : Nat) (p t : Side) (x : S) :
    run m n ⟨B,rep s1 n (x <: p),s1,t⟩ = ⟨B,x <: p,s1,rep s3 n t⟩ := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact (ih (s3 <: t)).trans (by rw [rep_last]; rfl)

/-- First `B2` crossing (rank one, with arbitrary scanned symbol to its left). -/
theorem enter (m) (n : Nat) (p : Side) (x : S) :
    run m (n+2) ⟨B,rep s1 n (s2 <: x <: p),s0,blank⟩ = ⟨A,p,x,rep s3 (n+2) blank⟩ := by
  cases n with
  | zero => rfl
  | succ k =>
    have h := cat m (sweepOnes m k (x <: p) (s3 <: blank) s2)
      (show run m 2 ⟨B,s2 <: x <: p,s1,rep s3 k (s3 <: blank)⟩ = _ from rfl)
    change run m (k+2) ⟨B,rep s1 k (s2 <: x <: p),s1,s3 <: blank⟩ = _
    rw [h, rep_last]; rfl

/-- Iterate the 3-step D3 zipper on an arbitrary word over {2,3}. -/
def word : List S → Side → Side
  | [],p => p
  | x::xs,p => x <: word xs p

theorem zip3 (m) (xs : List S) (hx : ∀ x ∈ xs, x = s2 ∨ x = s3) (p t : Side) :
  run m (3*xs.length) ⟨D,p,s3,s1 <: word xs t⟩ = ⟨D,rep s2 xs.length p,s3,s1 <: t⟩ := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hx' := hx x (by simp)
    have ih' := ih (fun a h => hx a (by simp [h])) (s2 <: p)
    have h : run m 3 ⟨D,p,s3,s1 <: word (x::xs) t⟩ = ⟨D,s2 <: p,s3,s1 <: word xs t⟩ := by
      rcases hx' with rfl|rfl <;> rfl
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]; rw [rep_last] at ih'; exact cat m h ih'

theorem zip4 (m) (xs : List S) (hx : ∀ x ∈ xs, x = s2 ∨ x = s3) (p t : Side) :
  run m (5*xs.length) ⟨D,p,s4,s1 <: word xs t⟩ = ⟨D,rep s3 xs.length p,s4,s1 <: t⟩ := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hx' := hx x (by simp)
    have ih' := ih (fun a h => hx a (by simp [h])) (s3 <: p)
    have h : run m 5 ⟨D,p,s4,s1 <: word (x::xs) t⟩ = ⟨D,s3 <: p,s4,s1 <: word xs t⟩ := by
      rcases hx' with rfl|rfl <;> rfl
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]; rw [rep_last] at ih'; exact cat m h ih'

theorem zeroBlank : s0 <: blank = blank := by funext i; cases i <;> rfl

/-! Each local `rfl` checks at most five table actions. Keeping the checkpoints
explicit avoids exponential unfolding in the kernel. `p` is never inspected. -/
theorem tail3 (m : M) (p : Side) : run m 41 ⟨D,s2 <: p,s3,s1 <: blank⟩ =
    ⟨B,s1 <: s2 <: s2 <: s1 <: s1 <: s0 <: p,s0,blank⟩ := by
  have h0 : run m 5 ⟨D,s2 <: p,s3,s1 <: blank⟩ = ⟨C,s0 <: s2 <: p,s1,s1 <: blank⟩ := rfl
  have h1 : run m 5 ⟨C,s0 <: s2 <: p,s1,s1 <: blank⟩ = ⟨D,s2 <: s0 <: s2 <: p,s1,s1 <: blank⟩ := rfl
  have h2 : run m 5 ⟨D,s2 <: s0 <: s2 <: p,s1,s1 <: blank⟩ = ⟨B,s0 <: s2 <: p,s2,s3 <: s2 <: blank⟩ := rfl
  have h3 : run m 5 ⟨B,s0 <: s2 <: p,s2,s3 <: s2 <: blank⟩ = ⟨D,s2 <: s3 <: s0 <: p,s3,s2 <: blank⟩ := rfl
  have h4 : run m 5 ⟨D,s2 <: s3 <: s0 <: p,s3,s2 <: blank⟩ = ⟨A,s3 <: s0 <: p,s2,s3 <: s3 <: s2 <: blank⟩ := rfl
  have h5 : run m 5 ⟨A,s3 <: s0 <: p,s2,s3 <: s3 <: s2 <: blank⟩ = ⟨B,s2 <: s3 <: s0 <: p,s0,s2 <: s2 <: blank⟩ := rfl
  have h6 : run m 5 ⟨B,s2 <: s3 <: s0 <: p,s0,s2 <: s2 <: blank⟩ = ⟨B,s1 <: s1 <: s1 <: s0 <: p,s2,s2 <: blank⟩ := rfl
  have h7 : run m 5 ⟨B,s1 <: s1 <: s1 <: s0 <: p,s2,s2 <: blank⟩ = ⟨A,s2 <: s2 <: s1 <: s1 <: s0 <: p,s3,blank⟩ := rfl
  have h8 : run m 1 ⟨A,s2 <: s2 <: s1 <: s1 <: s0 <: p,s3,blank⟩ = ⟨B,s1 <: s2 <: s2 <: s1 <: s1 <: s0 <: p,s0,blank⟩ := rfl
  exact (cat m (cat m (cat m (cat m (cat m (cat m (cat m (cat m h0 h1) h2) h3) h4) h5) h6) h7) h8).trans (by rfl)

theorem tail4U (p : Side) : run U 23 ⟨D,s3 <: p,s4,s1 <: blank⟩ =
    ⟨B,s1 <: s2 <: s1 <: s0 <: p,s0,blank⟩ := by
  have h0 : run U 5 ⟨D,s3 <: p,s4,s1 <: blank⟩ = ⟨E,s3 <: s3 <: p,s4,s1 <: blank⟩ := rfl
  have h1 : run U 5 ⟨E,s3 <: s3 <: p,s4,s1 <: blank⟩ = ⟨E,s2 <: p,s3,s1 <: s1 <: blank⟩ := rfl
  have h2 : run U 5 ⟨E,s2 <: p,s3,s1 <: s1 <: blank⟩ = ⟨C,s3 <: s0 <: p,s3,s0 <: blank⟩ := rfl
  have h3 : run U 5 ⟨C,s3 <: s0 <: p,s3,s0 <: blank⟩ = ⟨B,s1 <: s1 <: s0 <: p,s2,blank⟩ := rfl
  have h4 : run U 3 ⟨B,s1 <: s1 <: s0 <: p,s2,blank⟩ = ⟨B,s1 <: s2 <: s1 <: s0 <: p,s0,blank⟩ := rfl
  exact (cat U (cat U (cat U (cat U h0 h1) h2) h3) h4).trans (by rfl)

theorem tail4U0 (p : Side) : run U0 72 ⟨D,p,s4,s1 <: blank⟩ =
    ⟨B,s1 <: s2 <: s2 <: s1 <: s1 <: s0 <: s2 <: s2 <: p,s0,blank⟩ := by
  have h0 : run U0 5 ⟨D,p,s4,s1 <: blank⟩ = ⟨E,s3 <: p,s4,s1 <: blank⟩ := rfl
  have h1 : run U0 5 ⟨E,s3 <: p,s4,s1 <: blank⟩ = ⟨C,s0 <: s3 <: p,s1,s1 <: blank⟩ := rfl
  have h2 : run U0 5 ⟨C,s0 <: s3 <: p,s1,s1 <: blank⟩ = ⟨D,s2 <: s0 <: s3 <: p,s1,s1 <: blank⟩ := rfl
  have h3 : run U0 5 ⟨D,s2 <: s0 <: s3 <: p,s1,s1 <: blank⟩ = ⟨B,s0 <: s3 <: p,s2,s3 <: s2 <: blank⟩ := rfl
  have h4 : run U0 5 ⟨B,s0 <: s3 <: p,s2,s3 <: s2 <: blank⟩ = ⟨D,s2 <: p,s3,s1 <: s3 <: s2 <: blank⟩ := rfl
  have h5 : run U0 5 ⟨D,s2 <: p,s3,s1 <: s3 <: s2 <: blank⟩ = ⟨E,s3 <: s2 <: s2 <: s2 <: p,s2,blank⟩ := rfl
  have h6 : run U0 5 ⟨E,s3 <: s2 <: s2 <: s2 <: p,s2,blank⟩ = ⟨D,s2 <: s2 <: s2 <: p,s2,s1 <: s1 <: blank⟩ := rfl
  have h7 : run U0 5 ⟨D,s2 <: s2 <: s2 <: p,s2,s1 <: s1 <: blank⟩ = ⟨D,s0 <: s2 <: s2 <: s2 <: p,s3,s1 <: s1 <: blank⟩ := rfl
  have h8 : run U0 5 ⟨D,s0 <: s2 <: s2 <: s2 <: p,s3,s1 <: s1 <: blank⟩ = ⟨B,s2 <: s0 <: s2 <: s2 <: s2 <: p,s0,s2 <: blank⟩ := rfl
  have h9 : run U0 5 ⟨B,s2 <: s0 <: s2 <: s2 <: s2 <: p,s0,s2 <: blank⟩ = ⟨D,s3 <: s0 <: s2 <: s2 <: p,s3,s3 <: s2 <: blank⟩ := rfl
  have h10 : run U0 5 ⟨D,s3 <: s0 <: s2 <: s2 <: p,s3,s3 <: s2 <: blank⟩ = ⟨B,s2 <: s3 <: s0 <: s2 <: s2 <: p,s2,s3 <: s2 <: blank⟩ := rfl
  have h11 : run U0 5 ⟨B,s2 <: s3 <: s0 <: s2 <: s2 <: p,s2,s3 <: s2 <: blank⟩ = ⟨C,s0 <: s2 <: s3 <: s0 <: s2 <: s2 <: p,s0,s2 <: blank⟩ := rfl
  have h12 : run U0 5 ⟨C,s0 <: s2 <: s3 <: s0 <: s2 <: s2 <: p,s0,s2 <: blank⟩ = ⟨B,s1 <: s1 <: s0 <: s2 <: s2 <: p,s3,s2 <: s2 <: blank⟩ := rfl
  have h13 : run U0 5 ⟨B,s1 <: s1 <: s0 <: s2 <: s2 <: p,s3,s2 <: s2 <: blank⟩ = ⟨A,s2 <: s1 <: s1 <: s0 <: s2 <: s2 <: p,s1,s3 <: blank⟩ := rfl
  have h14 : run U0 2 ⟨A,s2 <: s1 <: s1 <: s0 <: s2 <: s2 <: p,s1,s3 <: blank⟩ = ⟨B,s1 <: s2 <: s2 <: s1 <: s1 <: s0 <: s2 <: s2 <: p,s0,blank⟩ := rfl
  exact (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 (cat U0 h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14).trans (by rfl)

theorem word_append (xs ys : List S) (p : Side) : word (xs++ys) p = word xs (word ys p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (cons x) ih

theorem word_rep (x : S) (n : Nat) (p : Side) : word (List.replicate n x) p = rep x n p := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (cons x) ih

/-- Directly usable zippers for the two adjacent uniform runs. -/
theorem zip3blocks (m) (a b : Nat) (p t : Side) :
  run m (3*(a+b)) ⟨D,p,s3,s1 <: rep s3 a (rep s2 b t)⟩ = ⟨D,rep s2 (a+b) p,s3,s1 <: t⟩ := by
  let xs := List.replicate a s3 ++ List.replicate b s2
  have h : ∀ x ∈ xs, x = s2 ∨ x = s3 := by simp [xs]; grind
  simpa only [xs,List.length_append,List.length_replicate,word_append,word_rep] using zip3 m xs h p t

theorem zip4blocks (m) (a b : Nat) (p t : Side) :
  run m (5*(a+b)) ⟨D,p,s4,s1 <: rep s3 a (rep s2 b t)⟩ = ⟨D,rep s3 (a+b) p,s4,s1 <: t⟩ := by
  let xs := List.replicate a s3 ++ List.replicate b s2
  have h : ∀ x ∈ xs, x = s2 ∨ x = s3 := by simp [xs]; grind
  simpa only [xs,List.length_append,List.length_replicate,word_append,word_rep] using zip4 m xs h p t

/-- `P marker 0 2^r 1^n [B0]`, where `p` is P read from right to left. -/
def marked (p : Side) (marker : S) (r n : Nat) : Cfg :=
  ⟨B,rep s1 n (rep s2 r (s0 <: marker <: p)),s0,blank⟩
def reset3 (p : Side) : Cfg := ⟨B,s1 <: s2 <: s2 <: s1 <: s1 <: s0 <: p,s0,blank⟩
def reset4 (p : Side) : Cfg := ⟨B,s1 <: s2 <: s1 <: s0 <: p,s0,blank⟩

theorem rankOneL3 (m) (p : Side) (n : Nat) :
    run m (4*n+50) (marked p s3 1 n) = reset3 (rep s2 (n+1) p) := by
  have a := enter m n (s3 <: p) s0
  have b : run m 1 ⟨A,s3 <: p,s0,rep s3 (n+2) blank⟩ = ⟨D,p,s3,s1 <: rep s3 (n+2) blank⟩ := rfl
  have c := zip3blocks m (n+2) 0 p blank
  have h := cat m (cat m (cat m a b) c) (tail3 m (rep s2 (n+1) p))
  rw [show 4*n+50 = n+2+1+3*(n+2+0)+41 by omega]; exact h

/-- Uniform sweeps. The cell at the head is part of the stream on the side
that is about to be eaten. These views avoid a spurious boundary condition. -/
def viewR (q : Q) (p t : Side) : Cfg := ⟨q,p,t 0,pop t⟩
def viewL (q : Q) (p t : Side) : Cfg := ⟨q,pop p,p 0,t⟩

theorem sweepR (m q x y) (rule : canonicalTable m q x = (y,R,q)) (n : Nat) (p t : Side) :
    run m n (viewR q p (rep x n t)) = viewR q (rep y n p) t := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h : step m (viewR q p (rep x (n+1) t)) = viewR q (y <: p) (rep x n t) := by simp [viewR,rep,step,cons,pop,rule] <;> rfl
    change run m n (step m _) = _; rw [h,ih,rep_last]; rfl

theorem sweepL (m q x y) (rule : canonicalTable m q x = (y,L,q)) (n : Nat) (p t : Side) :
    run m n (viewL q (rep x n p) t) = viewL q p (rep y n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have h : step m (viewL q (rep x (n+1) p) t) = viewL q (rep x n p) (y <: t) := by simp [viewL,rep,step,cons,pop,rule] <;> rfl
    change run m n (step m _) = _; rw [h,ih,rep_last]; rfl

/-- Peel actions. `turnBack` finishes at the next untouched symbol (top of u). -/
theorem turnBack (m) (k : Nat) (u t : Side) :
    run m (k+1) (viewL B (rep s0 k (s2 <: u)) t) = viewL A u (rep s3 (k+1) t) :=
  cat m (sweepL m B s0 s3 rfl k (s2 <: u) t)
    (show run m 1 (viewL B (s2 <: u) (rep s3 k t)) = _ from rfl)

theorem peelFirst (m) (a : Nat) (u : Side) :
    run m (2*a+3) ⟨A,u,s2,rep s3 a blank⟩ = viewL A u (rep s3 (a+1) (s2 <: blank)) := by
  have h1 : run m 1 ⟨A,u,s2,rep s3 a blank⟩ = viewR C (s2 <: u) (rep s3 a blank) := rfl
  have h2 := sweepR m C s3 s0 rfl a (s2 <: u) blank
  have h3 : run m 1 (viewR C (rep s0 a (s2 <: u)) blank) = viewL B (rep s0 a (s2 <: u)) (s2 <: blank) := rfl
  have h4 := turnBack m a u (s2 <: blank)
  rw [show 2*a+3 = 1+a+1+(a+1) by omega]; exact cat m (cat m (cat m h1 h2) h3) h4

theorem peelNext (m) (k : Nat) (u t : Side) :
    run m (2*k+5) ⟨A,u,s2,rep s3 (k+1) (s2 <: t)⟩ = viewL A u (rep s3 (k+1) (s2 <: s2 <: t)) := by
  have h1 : run m 1 ⟨A,u,s2,rep s3 (k+1) (s2 <: t)⟩ = viewR C (s2 <: u) (rep s3 (k+1) (s2 <: t)) := rfl
  have h2 := sweepR m C s3 s0 rfl (k+1) (s2 <: u) (s2 <: t)
  have h3 : run m 2 (viewR C (rep s0 (k+1) (s2 <: u)) (s2 <: t)) = viewL B (rep s0 k (s2 <: u)) (s2 <: s2 <: t) := rfl
  have h4 := turnBack m k u (s2 <: s2 <: t)
  rw [show 2*k+5 = 1+(k+1)+2+(k+1) by omega]; exact cat m (cat m (cat m h1 h2) h3) h4

theorem peelMany (m) (k i : Nat) (u t : Side) :
    run m ((2*k+5)*i) (viewL A (rep s2 i u) (rep s3 (k+1) (s2 <: t))) =
      viewL A u (rep s3 (k+1) (s2 <: rep s2 i t)) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    have a := peelNext m k (rep s2 i u) t
    have b := ih (s2 <: t)
    rw [Nat.mul_succ,Nat.add_comm]; rw [rep_last] at b; exact cat m a b

/-- Peel at rank = k+2, including its polynomial raw cost. -/
theorem peel (m) (k n : Nat) (x : S) (p : Side) :
    run m ((2*k+3)*n+9*k+9) ⟨B,rep s1 n (rep s2 (k+2) (x <: p)),s0,blank⟩ =
      ⟨A,p,x,rep s3 (n+3) (rep s2 (k+1) blank)⟩ := by
  have a := enter m n (rep s2 k (x <: p)) s2
  have b := peelFirst m (n+2) (rep s2 k (x <: p))
  have c := peelMany m (n+2) k (x <: p) blank
  rw [show (2*k+3)*n+9*k+9 = n+2+(2*(n+2)+3)+(2*(n+2)+5)*k by
    simp [Nat.mul_add,Nat.add_mul,Nat.mul_comm n k,Nat.mul_assoc]; omega]
  exact cat m (cat m a b) c

/-- Rank k+2 L3, both tables. -/
theorem regularL3 (m) (k n : Nat) (p : Side) :
    run m ((2*k+6)*n+12*k+63) (marked p s3 (k+2) n) = reset3 (rep s2 (n+k+3) p) := by
  have a := peel m k n s0 (s3 <: p)
  let t := rep s3 (n+3) (rep s2 (k+1) blank)
  have b : run m 1 ⟨A,s3 <: p,s0,t⟩ = ⟨D,p,s3,s1 <: t⟩ := rfl
  have c := zip3blocks m (n+3) (k+1) p blank
  rw [show n+3+(k+1) = n+k+3+1 by omega] at c
  rw [show (2*k+6)*n+12*k+63 = (2*k+3)*n+9*k+9+1+3*(n+k+3+1)+41 by simp [Nat.add_mul,Nat.mul_add]; omega]
  exact cat m (cat m (cat m a b) c) (tail3 m (rep s2 (n+k+3) p))

/-- Rank k+2 L4, changed U suffix. -/
theorem U_L4 (k n : Nat) (p : Side) :
    run U ((2*k+8)*n+14*k+53) (marked p s4 (k+2) n) = reset4 (rep s3 (n+k+3) p) := by
  have a := peel U k n s0 (s4 <: p)
  let t := rep s3 (n+3) (rep s2 (k+1) blank)
  have b : run U 1 ⟨A,s4 <: p,s0,t⟩ = ⟨D,p,s4,s1 <: t⟩ := rfl
  have c := zip4blocks U (n+3) (k+1) p blank
  rw [show n+3+(k+1) = n+k+3+1 by omega] at c
  rw [show (2*k+8)*n+14*k+53 = (2*k+3)*n+9*k+9+1+5*(n+k+3+1)+23 by simp [Nat.add_mul,Nat.mul_add]; omega]
  exact cat U (cat U (cat U a b) c) (tail4U (rep s3 (n+k+3) p))

theorem U0_L4 (k n : Nat) (p : Side) :
    run U0 ((2*k+8)*n+14*k+102) (marked p s4 (k+2) n) = reset3 (s2 <: s2 <: rep s3 (n+k+4) p) := by
  have a := peel U0 k n s0 (s4 <: p)
  let t := rep s3 (n+3) (rep s2 (k+1) blank)
  have b : run U0 1 ⟨A,s4 <: p,s0,t⟩ = ⟨D,p,s4,s1 <: t⟩ := rfl
  have c := zip4blocks U0 (n+3) (k+1) p blank
  rw [show n+3+(k+1) = n+k+4 by omega] at c
  rw [show (2*k+8)*n+14*k+102 = (2*k+3)*n+9*k+9+1+5*(n+k+4)+72 by simp [Nat.add_mul,Nat.mul_add]; omega]
  exact cat U0 (cat U0 (cat U0 a b) c) (tail4U0 (rep s3 (n+k+4) p))

/-- S3 cleanup, split at `[B2]` so the same final shift serves L2. -/
theorem cleanFront (m) (a : Nat) (p t : Side) :
    run m (a+2) ⟨A,p,s1,rep s3 (a+1) t⟩ = viewR B (rep s1 (a+1) (s2 <: p)) t := by
  have h : run m 2 ⟨A,p,s1,rep s3 (a+1) t⟩ = viewR B (s1 <: s2 <: p) (rep s3 a t) := rfl
  have g := sweepR m B s3 s1 rfl a (s1 <: s2 <: p) t
  rw [rep_last] at g; rw [Nat.add_comm]; exact cat m h g

theorem shift (m) (b : Nat) (p : Side) :
    run m (3*b+2) ⟨A,p,s1,s3 <: rep s2 b blank⟩ = ⟨B,s1 <: rep s2 (b+1) p,s0,blank⟩ := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    have h : run m 3 ⟨A,p,s1,s3 <: rep s2 (b+1) blank⟩ = ⟨A,s2 <: p,s1,s3 <: rep s2 b blank⟩ := rfl
    have g := ih (s2 <: p)
    rw [rep_last] at g
    rw [show 3*(b+1)+2 = 3+(3*b+2) by omega]; exact cat m h g

theorem cleanBack (m) (b : Nat) (p : Side) :
    run m (3*b+3) (viewR B (s1 <: p) (rep s2 (b+1) blank)) = ⟨B,s1 <: rep s2 (b+1) p,s0,blank⟩ := by
  have h : run m 1 (viewR B (s1 <: p) (rep s2 (b+1) blank)) = ⟨A,p,s1,s3 <: rep s2 b blank⟩ := rfl
  rw [show 3*b+3 = 1+(3*b+2) by omega]; exact cat m h (shift m b p)

/-- `P 2^r 1^n [B0]` (P represented by p). -/
def counter (p : Side) (r n : Nat) : Cfg := ⟨B,rep s1 n (rep s2 r p),s0,blank⟩

theorem rankOneL1 (m) (p : Side) (n : Nat) :
    run m (2*n+5) (counter (s1 <: p) 1 n) = counter p 1 (n+2) := by
  have a := enter m n p s1
  have b := cleanFront m (n+1) p blank
  rw [show 2*n+5=n+2+(n+1+2) by omega]; exact cat m a b

theorem regularL1 (m) (p : Side) (k n : Nat) :
    run m ((2*k+4)*n+12*k+16) (counter (s1 <: p) (k+2) n) =
      counter (rep s1 (n+2) (s2 <: p)) (k+1) 1 := by
  have a := peel m k n s1 p
  have b := cleanFront m (n+2) p (rep s2 (k+1) blank)
  have c := cleanBack m k (rep s1 (n+2) (s2 <: p))
  rw [show (2*k+4)*n+12*k+16=(2*k+3)*n+9*k+9+(n+2+2)+(3*k+3) by simp [Nat.add_mul]; omega]
  exact cat m (cat m a b) c

/-- Rank = k+2; at k=0 the turnaround reads a blank instead of another 2. -/
def delta : Nat → Nat | 0 => 1 | _+1 => 0

theorem turn (m) (k : Nat) (p : Side) :
    run m 4 ⟨D,s2 <: p,s2,rep s2 k blank⟩ = viewL A p (rep s3 (delta k+1) (rep s2 (k+1) blank)) := by
  cases k <;> rfl

theorem regularL2 (m) (p : Side) (k n : Nat) :
    run m ((2*k+12+2*delta k)*n+12*k+40+5*delta k) (marked p s2 (k+2) n) =
      counter (rep s1 (delta k+1) (s0 <: p)) (n+k+3) 1 := by
  have a := peel m k n s0 (s2 <: p)
  have b : run m 3 ⟨A,s2 <: p,s0,rep s3 (n+3) (rep s2 (k+1) blank)⟩ =
      viewR D (s3 <: s0 <: p) (rep s3 (n+3) (rep s2 (k+1) blank)) := rfl
  have c := sweepR m D s3 s2 rfl (n+3) (s3 <: s0 <: p) (rep s2 (k+1) blank)
  have d := turn m k (rep s2 (n+2) (s3 <: s0 <: p))
  have e := peelMany m (delta k) (n+2) (s3 <: s0 <: p) (rep s2 k blank)
  rw [rep_plus,show k+(n+2)=n+k+2 by omega] at e
  have f : run m 1 (viewL A (s3 <: s0 <: p) (rep s3 (delta k+1) (rep s2 (n+k+3) blank))) =
      viewR B (s1 <: s0 <: p) (rep s3 (delta k+1) (rep s2 (n+k+3) blank)) := rfl
  have g := sweepR m B s3 s1 rfl (delta k+1) (s1 <: s0 <: p) (rep s2 (n+k+3) blank)
  rw [rep_last] at g
  have h := cleanBack m (n+k+2) (rep s1 (delta k+1) (s0 <: p))
  rw [show (2*k+12+2*delta k)*n+12*k+40+5*delta k =
      (2*k+3)*n+9*k+9+3+(n+3)+4+((2*delta k+5)*(n+2))+1+(delta k+1)+(3*(n+k+2)+3) by
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]; omega]
  exact cat m (cat m (cat m (cat m (cat m (cat m (cat m a b) c) d) e) f) g) h

/-- On U0, L5 has two extra bounce transitions and one extra emitted 2. -/
def extra : M → Nat | U => 0 | U0 => 1

theorem bounce (m) (t : Side) : run m (6+2*extra m) ⟨A,blank,s0,t⟩ =
    ⟨D,rep s2 (extra m) (s4 <: blank),s3,t⟩ := by cases m <;> rfl

/-- L5. `halted a b` scans the first 3 of the finite final word
`1 3^(1+a) 2^b`, with zeros on both sides. -/
def halted (a b : Nat) : Cfg := ⟨Z,s1 <: blank,s3,rep s3 a (rep s2 b blank)⟩

theorem regularL5 (m) (k n : Nat) :
    run m ((2*k+9+2*delta k)*n+9*k+39+6*delta k+(7+2*delta k)*extra m)
      (counter blank (k+2) n) = halted (delta k) (n+k+4+extra m) := by
  have a := peel m k n s0 blank
  rw [zeroBlank] at a
  have b := bounce m (rep s3 (n+3) (rep s2 (k+1) blank))
  have c := sweepR m D s3 s2 rfl (n+4) (rep s2 (extra m) (s4 <: blank)) (rep s2 (k+1) blank)
  rw [rep_plus,show extra m+(n+4) = (n+3+extra m)+1 by omega] at c
  have d := turn m k (rep s2 (n+3+extra m) (s4 <: blank))
  have e := peelMany m (delta k) (n+3+extra m) (s4 <: blank) (rep s2 k blank)
  rw [rep_plus,show k+(n+3+extra m)=n+k+3+extra m by omega] at e
  have f : run m 1 (viewL A (s4 <: blank) (rep s3 (delta k+1) (s2 <: rep s2 (n+k+3+extra m) blank))) =
      halted (delta k) ((n+k+3+extra m)+1) := rfl
  rw [show n+k+4+extra m=(n+k+3+extra m)+1 by omega]
  rw [show (2*k+9+2*delta k)*n+9*k+39+6*delta k+(7+2*delta k)*extra m =
      (2*k+3)*n+9*k+9+(6+2*extra m)+(n+4)+4+(2*delta k+5)*(n+3+extra m)+1 by
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]; omega]
  exact cat m (cat m (cat m (cat m (cat m a b) c) d) e) f

/- A finite-support implementation is used only to compress the literal
boot calculation. Both lists are zero-padded; consistency with the original
interpreter is proved on *all* finite zippers before any closed reduction. -/
private structure Lit where
  q : Q
  l : List S
  s : S
  r : List S
  deriving DecidableEq, Repr
private def litStep (m : M) : Lit → Lit
  | ⟨q,l,s,r⟩ => match canonicalTable m q s with
    | (w,L,d) => match l with
      | [] => ⟨d,[],s0,w::r⟩
      | x::xs => ⟨d,xs,x,w::r⟩
    | (w,R,d) => match r with
      | [] => ⟨d,w::l,s0,[]⟩
      | x::xs => ⟨d,w::l,x,xs⟩
private def emb : Lit → Cfg
  | ⟨q,l,s,r⟩ => ⟨q,word l blank,s,word r blank⟩
private theorem litSound (m) (c) : emb (litStep m c) = step m (emb c) := by
  obtain ⟨q,l,s,r⟩ := c
  obtain ⟨w,d,q',h⟩ : ∃ w d q', canonicalTable m q s = (w,d,q') := by
    cases ht : canonicalTable m q s with | mk w z => cases z with | mk d q' => exact ⟨w,d,q',rfl⟩
  cases d <;> cases l <;> cases r <;> simp [step,litStep,emb,word,h,blank,cons] <;> rfl
private def litRun (m : M) : Nat → Lit → Lit
  | 0, c => c
  | n+1, c => litRun m n (litStep m c)
private theorem litRunSound (m n c) : emb (litRun m n c) = run m n (emb c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [litRun,ih,litSound,run]

private theorem U_bootCalc : litRun U 153 ⟨A,[],s0,[]⟩ =
    ⟨B,[s1,s2,s2,s1,s1,s0,s2,s2,s2,s2,s3,s2,s4],s0,[]⟩ := by decide
private theorem U0_bootCalc : litRun U0 667 ⟨A,[],s0,[]⟩ =
    ⟨B,[s1]++List.replicate 22 s2++[s1,s1,s0,s4],s0,[]⟩ := by decide

theorem boot : run U 153 ⟨A,blank,s0,blank⟩ =
    ⟨B,word [s1,s2,s2,s1,s1,s0,s2,s2,s2,s2,s3,s2,s4] blank,s0,blank⟩ := by
  have h := litRunSound U 153 ⟨A,[],s0,[]⟩
  rw [U_bootCalc] at h; exact h.symm

theorem U0_boot667 : run U0 667 ⟨A,blank,s0,blank⟩ = counter (s1 <: s1 <: s0 <: s4 <: blank) 22 1 := by
  have h := litRunSound U0 667 ⟨A,[],s0,[]⟩
  rw [U0_bootCalc] at h; exact h.symm

/-- Z is first reached on the indicated transition, not just attained at or before it. -/
theorem stayPast (m n c) (h : c.q = past) : (run m n c).q = past := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => apply ih; simp only [step,h,canonicalTable]

theorem firstHalt (m n c) (h : (run m n c).q = Z) {i : Nat} (hi : i<n) : (run m i c).q ≠ Z := by
  intro hbad
  let d := run m i c
  have h1 : (step m d).q = past := by simp only [step,show d.q = Z from hbad,canonicalTable]
  have hp := stayPast m (n-i-1) (step m d) h1
  have heq := cat m (show run m i c = d from rfl)
    (show run m ((n-i-1)+1) d = run m (n-i-1) (step m d) from rfl)
  rw [show i+(n-i-1+1)=n by omega] at heq
  rw [heq,hp] at h; contradiction

/-- Cardinality without evaluating an infinite sum. A side has exactly `k`
nonblanks if Fin k indexes its nonzero sites injectively and exhaustively. -/
def sideScore (p : Side) (k : Nat) : Prop := ∃ f : Fin k → Nat,
  Function.Injective f ∧ ∀ i, p i ≠ s0 ↔ ∃ j, f j = i

def score (c : Cfg) (n : Nat) : Prop := ∃ l r, sideScore c.left l ∧ sideScore c.right r ∧
  l + r + (if c.scan = s0 then 0 else 1) = n

private theorem blockScore (t : Side) (k : Nat) (h : ∀ i, t i ≠ s0 ↔ i<k) : sideScore t k := by
  refine ⟨Fin.val,fun a b hab => Fin.ext hab,?_⟩
  intro i; rw [h]; exact ⟨fun hi => ⟨⟨i,hi⟩,rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.isLt⟩

private theorem nonblankRun {x : S} (h : x ≠ s0) (n : Nat) {p : Side} {k : Nat}
    (hp : ∀ i, p i ≠ s0 ↔ i<k) : ∀ i, rep x n p i ≠ s0 ↔ i<n+k := by
  induction n with
  | zero => simpa only [rep,Nat.zero_add] using hp
  | succ n ih =>
    intro i; cases i with
    | zero => exact ⟨fun _ => by omega,fun _ => h⟩
    | succ i => change rep x n p i ≠ s0 ↔ _; rw [ih]; omega

theorem haltedScore (a b : Nat) : score (halted a b) (a+b+2) := by
  have z : ∀ i, blank i ≠ s0 ↔ i<0 := by simp [blank]
  have l := nonblankRun (x:=s1) (by decide) 1 z
  have r := nonblankRun (x:=s3) (by decide) a (nonblankRun (x:=s2) (by decide) b z)
  exact ⟨1,a+b,blockScore _ _ l,blockScore _ _ r,by simp [halted]; omega⟩

end Raw
