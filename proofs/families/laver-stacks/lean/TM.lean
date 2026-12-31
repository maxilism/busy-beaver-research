-- maxilism | CC BY 4.0 for original contributions
import StackBase
namespace TM
abbrev W := List Nat
abbrev Cmd := Nat × Bool × Nat
abbrev Machine := Nat → Nat → Cmd
abbrev Z : Nat := 26
structure Cfg where
  q : Nat
  l : W
  h : Nat
  r : W
  deriving DecidableEq, Repr

def push (x : Nat) (w : W) : W :=
  if w.isEmpty && x == 0 then [] else x :: w

def trim : W → W
  | [] => []
  | x :: w => push x (trim w)

def R (q : Nat) (l r : W) : Cfg := ⟨q, trim l, r.headD 0, trim r.tail⟩
def L (q : Nat) (l r : W) : Cfg := ⟨q, trim l.tail, l.headD 0, trim r⟩

def step (M : Machine) (c : Cfg) : Cfg :=
  let (y,b,t) := M c.q c.h
  if b then ⟨t, push y c.l, c.r.headD 0, c.r.tail⟩
  else ⟨t, c.l.tail, c.l.headD 0, push y c.r⟩

def blank : Cfg := R 0 [] []

inductive Runs (M : Machine) : Nat → Cfg → Cfg → Prop
  | nil (a : Cfg) : Runs M 0 a a
  | cons {n a b} : a.q ≠ Z → Runs M n (step M a) b → Runs M (n+1) a b

def Many (M : Machine) (k : Nat) (a b : Cfg) := ∃ n, k ≤ n ∧ Runs M n a b
abbrev Later (M : Machine) := Many M 1
abbrev Star (M : Machine) := Many M 0
def Stop (M : Machine) (a : Cfg) : Prop := ∃ b, Star M a b ∧ b.q = Z

end TM

namespace TM

def rcut (q : Nat) (l r : W) : Cfg := R q l.reverse r
def lcut (q : Nat) (l r : W) : Cfg := L q l.reverse r

variable {M : Machine} {a b c : Cfg} {n k j : Nat}

theorem Runs.trans (u : Runs M n a b) (v : Runs M k b c) : Runs M (n+k) a c := by
  induction u with
  | nil => simpa using v
  | @cons i a b h r ih =>
    rw [Nat.succ_add]
    exact Runs.cons h (ih v)

theorem Many.trans (u : Many M k a b) (v : Many M j b c) : Many M (k+j) a c := by
  obtain ⟨x,hx,r⟩ := u
  obtain ⟨y,hy,s⟩ := v
  exact ⟨x+y, Nat.add_le_add hx hy, r.trans s⟩

theorem Many.weaken (u : Many M k a b) (h : j ≤ k) : Many M j a b := by
  obtain ⟨x,hx,r⟩ := u
  exact ⟨x, Nat.le_trans h hx, r⟩

theorem Star.refl (M : Machine) (a : Cfg) : Star M a a := ⟨0, Nat.le_refl _, Runs.nil a⟩

theorem Later.trans (u : Later M a b) (v : Later M b c) : Later M a c :=
  (Many.trans u v).weaken (by decide)

theorem Star.trans (u : Star M a b) (v : Star M b c) : Star M a c := Many.trans u v

theorem Later.star (u : Later M a b) (v : Star M b c) : Later M a c := Many.trans u v

theorem Star.later (u : Star M a b) (v : Later M b c) : Later M a c := Many.trans u v

theorem Star.stop (u : Star M a b) (v : Stop M b) : Stop M a := by
  obtain ⟨z,hz,hq⟩ := v
  exact ⟨z, Star.trans u hz, hq⟩

theorem Later.stop (u : Later M a b) (v : Stop M b) : Stop M a := Star.stop (u.weaken (by decide)) v

theorem Stop.halt (M : Machine) {a : Cfg} (h : a.q = Z) : Stop M a := ⟨a, Star.refl M a, h⟩

theorem one (M : Machine) (a : Cfg) (ha : a.q ≠ Z) : Later M a (step M a) :=
  ⟨1,Nat.le_refl _, Runs.cons ha (Runs.nil _)⟩

private theorem hd (w : W) : (trim w).headD 0 = w.headD 0 := by
  cases w with
  | nil => rfl
  | cons x w =>
    change (push x (trim w)).headD 0 = x
    unfold push
    split
    · rename_i h; simp at h; exact h.2.symm
    · rfl

private theorem tl (w : W) : (trim w).tail = trim w.tail := by
  cases w with
  | nil => rfl
  | cons x w =>
    change (push x (trim w)).tail = trim w
    unfold push
    split
    · rename_i h; simp at h; exact h.1.symm
    · rfl

variable {q x y t : Nat}

theorem rr (l r : W) (hq : q ≠ Z) (h : M q x = (y,true,t)) :
    Later M (R q l (x::r)) (R t (y::l) r) := by
  have u := one M (R q l (x::r)) hq
  simpa only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, step,R,trim,h,hd,tl] using u

theorem rl (l r : W) (hq : q ≠ Z) (h : M q x = (y,false,t)) :
    Later M (R q l (x::r)) (L t l (y::r)) := by
  have u := one M (R q l (x::r)) hq
  simpa only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, step,R,L,trim,h,hd,tl] using u

theorem lr (l r : W) (hq : q ≠ Z) (h : M q x = (y,true,t)) :
    Later M (L q (x::l) r) (R t (y::l) r) := by
  have u := one M (L q (x::l) r) hq
  simpa only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, step,R,L,trim,h,hd,tl] using u

theorem ll (l r : W) (hq : q ≠ Z) (h : M q x = (y,false,t)) :
    Later M (L q (x::l) r) (L t l (y::r)) := by
  have u := one M (L q (x::l) r) hq
  simpa only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, step,L,trim,h,hd,tl] using u

theorem rr0 (l : W) (hq : q ≠ Z) (h : M q 0 = (y,true,t)) :
    Later M (R q l []) (R t (y::l) []) := rr l [] hq h

theorem rl0 (l : W) (hq : q ≠ Z) (h : M q 0 = (y,false,t)) :
    Later M (R q l []) (L t l [y]) := rl l [] hq h

theorem lr0 (r : W) (hq : q ≠ Z) (h : M q 0 = (y,true,t)) :
    Later M (L q [] r) (R t [y] r) := lr [] r hq h

theorem ll0 (r : W) (hq : q ≠ Z) (h : M q 0 = (y,false,t)) :
    Later M (L q [] r) (L t [] (y::r)) := ll [] r hq h

theorem rr' (l r : W) (hq : q ≠ Z) (h : M q x = (y,true,t)) :
    Later M (rcut q l (x::r)) (rcut t (l ++ [y]) r) := by
  simpa [rcut] using rr l.reverse r hq h

theorem rl' (l r : W) (hq : q ≠ Z) (h : M q x = (y,false,t)) :
    Later M (rcut q l (x::r)) (lcut t l (y::r)) := rl _ _ hq h

theorem lr' (l r : W) (hq : q ≠ Z) (h : M q x = (y,true,t)) :
    Later M (lcut q (l ++ [x]) r) (rcut t (l ++ [y]) r) := by
  simpa [lcut,rcut] using lr l.reverse r hq h

theorem ll' (l r : W) (hq : q ≠ Z) (h : M q x = (y,false,t)) :
    Later M (lcut q (l ++ [x]) r) (lcut t l (y::r)) := by
  simpa [lcut] using ll l.reverse r hq h

theorem rr0' (l : W) (hq : q ≠ Z) (h : M q 0 = (y,true,t)) :
    Later M (rcut q l []) (rcut t (l ++ [y]) []) := rr' l [] hq h

theorem rl0' (l : W) (hq : q ≠ Z) (h : M q 0 = (y,false,t)) :
    Later M (rcut q l []) (lcut t l [y]) := rl' l [] hq h

theorem lr0' (r : W) (hq : q ≠ Z) (h : M q 0 = (y,true,t)) :
    Later M (lcut q [] r) (rcut t [y] r) := lr' [] r hq h

theorem ll0' (r : W) (hq : q ≠ Z) (h : M q 0 = (y,false,t)) :
    Later M (lcut q [] r) (lcut t [] (y::r)) := ll' [] r hq h

end TM

namespace TM
abbrev Size (M : Machine) (n k : Nat) : Prop :=
  0 < n ∧ n ≤ Z ∧ 0 < k ∧ ∀ q : Fin n, ∀ x : Fin k,
    (M q x).1 < k ∧ ((M q x).2.2 < n ∨ (M q x).2.2 = Z)
end TM

namespace TM
variable {M : Machine} {a b c : Cfg} {n k j : Nat}

def run (M : Machine) : Nat → Cfg → Option Cfg
  | 0, a => some a
  | n+1, a => if a.q = Z then none else run M n (step M a)

theorem run_runs (h : run M n a = some b) : Runs M n a b := by
  induction n generalizing a with
  | zero => simp [run] at h; subst b; exact Runs.nil _
  | succ n ih =>
    rw [run] at h
    split at h
    · contradiction
    · exact Runs.cons (by assumption) (ih h)

theorem run_many (h : run M n a = some b) : Many M n a b := ⟨n, Nat.le_refl _, run_runs h⟩

def Halts (M : Machine) (k : Nat) : Prop := ∃ a, Runs M k blank a ∧ a.q = Z

theorem chain_many (h : LaverStacks.Chain (Later M) k b c) : Many M k b c := by
  induction h with
  | nil => exact Star.refl _ _
  | @cons j s u v f r ih => rw [Nat.add_comm]; exact Many.trans f ih

theorem Many.chain (h : Many M n a b) (hc : LaverStacks.Chain (Later M) k b c) : Many M (n+k) a c :=
  h.trans (chain_many hc)

theorem Many.halts (h : Many M n blank a) (hs : Stop M a) : ∃ k, n ≤ k ∧ Halts M k := by
  obtain ⟨b,s,hq⟩ := hs
  obtain ⟨k,hk,r⟩ := h.trans s
  exact ⟨k,hk,b,r,hq⟩

theorem Runs.bound (u : Runs M n a b) (v : Runs M k a c) (hz : c.q = Z) : n ≤ k := by
  induction u generalizing k with
  | nil => exact Nat.zero_le _
  | cons h r ih =>
    cases v with
    | nil => contradiction
    | cons _ v => exact Nat.succ_le_succ (ih v)

theorem Many.bound (h : Many M n blank a) (hk : Halts M k) : n ≤ k := by
  obtain ⟨i,hi,r⟩ := h
  obtain ⟨b,s,hq⟩ := hk
  exact Nat.le_trans hi (r.bound s hq)

theorem Halts.unique (h : Halts M n) (h' : Halts M k) : n = k := by
  obtain ⟨a,r,hq⟩ := h
  obtain ⟨b,s,hq'⟩ := h'
  exact Nat.le_antisymm (r.bound s hq') (s.bound r hq)
end TM

#print axioms TM.Runs.trans
#print axioms TM.Many.trans
#print axioms TM.Many.weaken
#print axioms TM.Star.refl
#print axioms TM.Later.trans
#print axioms TM.Star.trans
#print axioms TM.Later.star
#print axioms TM.Star.later
#print axioms TM.Star.stop
#print axioms TM.Later.stop
#print axioms TM.Stop.halt
#print axioms TM.one
#print axioms TM.rr
#print axioms TM.rl
#print axioms TM.lr
#print axioms TM.ll
#print axioms TM.rr0
#print axioms TM.rl0
#print axioms TM.lr0
#print axioms TM.ll0
#print axioms TM.rr'
#print axioms TM.rl'
#print axioms TM.lr'
#print axioms TM.ll'
#print axioms TM.rr0'
#print axioms TM.rl0'
#print axioms TM.lr0'
#print axioms TM.ll0'
#print axioms TM.run_runs
#print axioms TM.run_many
#print axioms TM.chain_many
#print axioms TM.Many.chain
#print axioms TM.Many.halts
#print axioms TM.Runs.bound
#print axioms TM.Many.bound
#print axioms TM.Halts.unique
