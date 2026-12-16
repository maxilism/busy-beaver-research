-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import ScoreBound

namespace Record
open Eight Eight.Q

def machine : Table
  | F, false => some ⟨true,false,H⟩
  | H, false => some ⟨false,false,E⟩
  | H, true => some ⟨false,false,B⟩
  | q,b => m3 q b

def swap : Q → Q | A => F | F => A | q => q
def standard (q : Q) (b : Bool) : Option Action :=
  (machine (swap q) b).map fun a => {a with dest := swap a.dest}
theorem printed_standard : code standard [A,B,C,D,E,F,G,H] =
  "1LH1RZ_1LC1RF_1RE0LD_0RB0LG_1RA0RC_1RB0LC_0LC1RB_0LE0LB" := by decide

def relabel (c : Cfg) : Cfg := {c with q := swap c.q}
theorem swap_step (c : Cfg) : step standard (relabel c) = relabel (step machine c) := by
  rcases c with ⟨q,pos,l,b,r⟩
  cases q <;> cases b <;> rfl
theorem swap_run (n : Nat) (c : Cfg) : run standard n (relabel c) = relabel (run machine n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [run,swap_step,ih,run]

def blankF : Cfg := ⟨F,0,[],false,[]⟩
def twoMarks : Cfg := ⟨B,-3,[],false,[false,true,true]⟩
theorem bootstrap : run machine 5 blankF = twoMarks := rfl

def guarded (c : Cfg) : Prop := c.q ≠ H ∧
  (c.q = E → ∃ l, c.left = true::l) ∧
  (c.q = F → ∃ l, c.left = true::true::l)
theorem marks_guarded : guarded twoMarks := by simp [twoMarks,guarded]
theorem guards_step (c : Cfg) (h : guarded c) : guarded (step m3 c) := by
  rcases c with ⟨q,pos,l,b,r⟩
  cases q <;> cases b <;> simp_all [guarded,step,m3,exec,pushCell]

def cost (c : Cfg) : Nat := if c.q = F ∧ c.read = false then 5 else 1
theorem one (c : Cfg) (h : guarded c) : run machine (cost c) c = step m3 c := by
  rcases c with ⟨q,pos,l,b,r⟩
  cases q <;> cases b <;> try rfl
  all_goals simp_all [guarded]
  obtain ⟨tail,rfl⟩ := h
  simp [cost,run,step,m3,machine,exec,pushCell]

theorem from_guard (n : Nat) (c : Cfg) (h : guarded c) :
    ∃ t, run machine t c = run m3 n c := by
  induction n generalizing c with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (step m3 c) (guards_step c h)
    exact ⟨cost c+t, by rw [run_add,one c h,ht,run]⟩

theorem transfer (n : Nat) : ∃ t, run standard t blank = relabel (run m3 n twoMarks) := by
  obtain ⟨t,ht⟩ := from_guard n twoMarks marks_guarded
  refine ⟨5+t,?_⟩
  change run standard (5+t) (relabel blankF) = _
  rw [swap_run,run_add,bootstrap,ht]

open Recursion (iter f)
private theorem iter_tail (g : Nat → Nat) (n x : Nat) : iter g (n+1) x = g (iter g n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (g x)
private theorem iter_add (g : Nat → Nat) (a b x : Nat) : iter g (a+b) x = iter g b (iter g a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (g x)
private theorem iter_growth {g : Nat → Nat} (h : ∀ n,n < g n) (k x : Nat) :
    k+x ≤ iter g k x := by
  induction k generalizing x with
  | zero => simp [iter]
  | succ k ih => rw [iter]; have := ih (g x); have := h x; omega
private theorem f_grows (k x : Nat) : x < f k x := by
  induction k generalizing x with
  | zero => simp [f]
  | succ k ih =>
    change x < iter (f k) (2*x+2) 0
    have := iter_growth ih (2*x+2) 0
    omega
private theorem f_mono (k : Nat) {a b : Nat} (ab : a ≤ b) : f k a ≤ f k b := by
  cases k with
  | zero => simp [f]; omega
  | succ k =>
    change iter (f k) (2*a+2) 0 ≤ iter (f k) (2*b+2) 0
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : 2*a+2 ≤ 2*b+2)
    rw [hd,iter_add (f k) (2*a+2) d 0]
    have := iter_growth (f_grows k) d (iter (f k) (2*a+2) 0)
    omega

private theorem iter_compare {g h : Nat → Nat} (gh : ∀ n,g n ≤ h n)
    (mono : ∀ {u v}, u≤v → h u ≤ h v) (k : Nat) {a b : Nat} (ab : a≤b) :
    iter g k a ≤ iter h k b := by
  induction k generalizing a b with
  | zero => exact ab
  | succ k ih => exact ih (Nat.le_trans (gh a) (mono ab))

-- The evaluator hierarchy majorizes each finite level of the published FGH.
theorem level_lower (k n : Nat) : ScoreBound.F k n ≤ f k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    change iter (ScoreBound.F k) n n ≤ iter (f k) (2*n+2) 0
    rw [show 2*n+2=(n+2)+n by omega, iter_add]
    have := iter_growth (f_grows k) (n+2) 0
    exact iter_compare ih (f_mono k) n (by omega)

private theorem base_step (k : Nat) : f k 0 < f (k+1) 0 := f_grows k (f k 0)
private theorem base_mono {j k : Nat} (h : j ≤ k) : f j 0 ≤ f k 0 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (base_step _))
private theorem base_large (k : Nat) : k+1 ≤ f k 0 := by
  induction k with
  | zero => decide
  | succ k ih => have := base_step k; omega
theorem diagonal (t : Nat) : ScoreBound.fw t ≤ f (t+1) 0 := by
  exact Nat.le_trans (level_lower t t) (f_mono t (by have := base_large t; omega : t ≤ f t 0))

private theorem upper_generic (t k p m : Nat) (h : t+1 ≤ k) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    let x := iter (f k) p 0
    let y := iter (f (4*x)) m 0
    let z := f (4*y+1) x
    ScoreBound.fw (ScoreBound.fw (ScoreBound.fw t)) < 16*z+8*y+24 := by
  dsimp only
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [iter_add (f k) 1 p 0]
  let x := iter (f k) p (f k 0)
  change _ < 16*f (4*(iter (f (4*x)) (1+m) 0)+1) x + 8*(iter (f (4*x)) (1+m) 0)+24
  rw [iter_add (f (4*x)) 1 m 0]
  let y := iter (f (4*x)) m (f (4*x) 0)
  change _ < 16*f (4*y+1) x+8*y+24
  have xl : f k 0 ≤ x := by
    have := iter_growth (f_grows k) p (f k 0)
    change _ ≤ iter (f k) p (f k 0)
    omega
  have hx := Nat.le_trans (diagonal t) (Nat.le_trans (base_mono h) xl)
  have xpos := base_large k
  have rangeY : ScoreBound.fw t + 1 ≤ 4*x := by omega
  have yl : f (4*x) 0 ≤ y := by
    have := iter_growth (f_grows (4*x)) m (f (4*x) 0)
    change _ ≤ iter (f (4*x)) m (f (4*x) 0)
    omega
  have hy := Nat.le_trans (diagonal (ScoreBound.fw t)) (Nat.le_trans (base_mono rangeY) yl)
  have rangeZ : ScoreBound.fw (ScoreBound.fw t) + 1 ≤ 4*y+1 := by omega
  have hz := Nat.le_trans (diagonal (ScoreBound.fw (ScoreBound.fw t)))
    (Nat.le_trans (base_mono rangeZ) (f_mono (4*y+1) (Nat.zero_le x)))
  omega

private theorem upper_rank_score (t j p : Nat) (h : t+1 ≤ RankSix.rank j) (hp : 1 ≤ p) :
    ScoreBound.fw (ScoreBound.fw (ScoreBound.fw t)) < RankSix.score j p :=
  upper_generic t (RankSix.rank j) p (j+3) h hp (by omega)

theorem beats_M8_upper : ScoreBound.fw (ScoreBound.fw (ScoreBound.fw 13)) < RankSix.score 27 2 :=
  upper_rank_score 13 27 2 (by decide) (by decide)

private theorem exact_general (j p : Nat) : let a := Recursion.H (RankSix.rank j) (p+2)
    let b := Recursion.H (2*a-8) (j+5)
    let c := Recursion.H (2*b-8) a
    RankSix.score j p = 8*c+4*b-24 := by
  obtain ⟨ha,hb,hc⟩ := RankSix.constants j p
  rw [(RankSix.terminal_weight j p).2, hc, hb, ha]

private theorem exact_indices (j p rank arg1 arg2 : Nat)
    (hr : RankSix.rank j = rank) (h1 : p+2=arg1) (h2 : j+5=arg2) :
    let a := Recursion.H rank arg1
    let b := Recursion.H (2*a-8) arg2
    let c := Recursion.H (2*b-8) a
    RankSix.score j p = 8*c+4*b-24 := by
  subst rank; subst arg1; subst arg2
  exact exact_general j p

theorem exact_score : let a := Recursion.H 56 4
    let b := Recursion.H (2*a-8) 32
    let c := Recursion.H (2*b-8) a
    RankSix.score 27 2 = 8*c+4*b-24 := exact_indices 27 2 56 4 32 rfl rfl rfl

#print axioms printed_standard
#print axioms transfer
#print axioms beats_M8_upper
#print axioms exact_score
end Record
