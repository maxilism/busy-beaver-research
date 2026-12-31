-- maxilism | CC BY 4.0 for original contributions
/- Arithmetic sweeps of the 7×4 controller. Ordered-stack algorithm and
   machine basis: hzyhhzy, busy-beaver-results/multicolor-laver/ordered. -/
import SevenMachine

namespace Seven
open TM hiding L R

/-- Removing a leading top element uses `A2`, `G3` and `D1`. -/
theorem pop (U : W) : Later M (R A [3] (2 :: U)) (R A [3] U) := by
  refine Later.trans (sRA2 _ _) ?_
  refine Later.trans (sLG3 [] _) ?_
  exact sRD1 [] U

/-- Common scan: A writes the first run, G turns the cut around the separator,
    B writes the second run. B will read blank or a further separator. -/
private theorem seek (p d : Nat) (U : W) :
    Later M (R A [3] (rep p 1 ++ 1 :: 2 :: (rep d 1 ++ U)))
      (R B ([3] ++ rep p 2 ++ [1] ++ [1] ++ rep d 2) U) := by
  refine Star.later (runA1 p _ _) ?_
  refine Later.trans (sRA1 _ _) ?_
  refine Later.trans (sRA2 _ _) ?_
  refine Later.trans (sLG2 _ _) ?_
  refine Later.star (sRG1 _ _) ?_
  exact runB1 d _ _

theorem single (p d : Nat) :
    Stop M (R A [3] (rep p 1 ++ [1,2] ++ rep d 1)) := by
  have h := seek p d []
  rw [List.append_nil] at h
  rw [List.append_assoc]
  refine Later.stop h ?_
  refine Later.stop (sRB0 _) ?_
  exact Stop.halt M rfl

/-- The E loop keeps i additional ones to the left of the shifted separator,
    where i counts ones in the already visited prefix U of the argument. -/
private def phase (p d i : Nat) (U V : W) :=
  R E (rep p 2 ++ rep (i+3) 1 ++ rep (d+1) 2 ++ flipW U) V

private theorem shift (p : Nat) : [2] ++ rep p 2 = rep p 2 ++ [2] := by
  rw [← List.replicate_succ' (n := p) (a := 2), List.replicate_succ]
  rfl

private theorem start (p d : Nat) (V : W) :
    Later M (R A [3] (rep p 1 ++ 1 :: 2 :: (rep d 1 ++ 2 :: V)))
      (phase p d 0 [] V) := by
  refine Later.trans (seek p d _) ?_
  refine Later.trans (sRB2 _ _) ?_
  refine Star.later (runF2 d _ _) ?_
  refine Later.trans (sLF1 _ _) ?_
  refine Later.trans (sLF1 _ _) ?_
  refine Star.later (runF2 p _ _) ?_
  refine Later.trans (sLF3 [] _) ?_
  refine Star.later (runD3 p _ _) ?_
  refine Later.trans (sRD2 _ _) ?_
  rw [List.nil_append, shift p]
  refine Later.trans (sLE2 _ _) ?_
  refine Later.trans (sRE2 _ _) ?_
  refine Later.trans (sRE2 _ _) ?_
  refine Star.later (runE3 d _ _) ?_
  unfold phase
  rw [show flipW [] = [] from rfl, List.append_nil,
      rep_succ' d 2, ← List.append_assoc]
  rw [show rep (0+3) 1 = [1] ++ [1] ++ [1] from rfl,
      ← List.append_assoc _ ([1] ++ [1]) [1], ← List.append_assoc _ [1] [1]]
  exact sRE3 _ _

/-- A two in the argument simply extends the complemented prefix. -/
private theorem eat2 (p d i : Nat) (U V : W) :
    Later M (phase p d i U (2 :: V)) (phase p d i (U ++ [2]) V) := by
  unfold phase flipW
  rw [List.map_append, ← List.append_assoc]
  exact sRE2 _ _

/-- A one causes an F pass to the left margin, then a D and E return.
    This increments the run of i+3 ones and extends the complemented prefix. -/
private theorem eat1 (p d i : Nat) (U V : W) (hu : Good U) :
    Later M (phase p d i U (1 :: V)) (phase p d (i+1) (U ++ [1]) V) := by
  have hw := good_flip U hu
  unfold phase
  refine Later.trans (sRE1 _ _) ?_
  refine Star.later (runF (flipW U) hw _ _) ?_
  refine Star.later (runF2 (d+1) _ _) ?_
  refine Star.later (runF1 (i+3) _ _) ?_
  refine Star.later (runF2 p [] _) ?_
  refine Later.trans (sLF0 _) ?_
  refine Star.later (runD3 p _ _) ?_
  rw [shift p, rep_succ (i+2) 2]
  refine Later.trans (sRD2 _ _) ?_
  refine Later.trans (sLE2 _ _) ?_
  refine Star.later (runE2 (i+3) _ _) ?_
  refine Star.later (runE3 (d+1) _ _) ?_
  refine Star.later (runE (flipW U) hw _ _) ?_
  have he : flipW (U ++ [1]) = flipW U ++ [2] := by
    unfold flipW; rw [List.map_append]; rfl
  rw [he, ← List.append_assoc, List.append_assoc (rep p 2) [1] (rep (i+3) 1)]
  exact sRE3 _ _

private def outWord (p d j : Nat) (U : W) :=
  R A [3] (rep p 1 ++ (rep (j+3) 2 ++ (rep (d+1) 1 ++ U)))

/-- At the end of the argument, E hands off to C which restores U while
    complementing the number runs. -/
private theorem finish (p d i : Nat) (U : W) (hu : Good U) :
    Later M (phase p d i U []) (outWord p d i U) := by
  unfold phase outWord
  refine Later.trans (sRE0 _) ?_
  refine Star.later (runC (flipW U) (good_flip U hu) _ []) ?_
  refine Star.later (runC2 (d+1) _ _) ?_
  refine Star.later (runC1 (i+3) _ _) ?_
  refine Star.later (runC2 p [] _) ?_
  rw [flip_flip U hu, List.append_nil]
  exact sLC0 _

private theorem traverse (p d i : Nat) (U V : W) (hu : Good U) (hv : Good V) :
    Later M (phase p d i U V) (outWord p d (i + count V) (U ++ V)) := by
  induction V generalizing i U with
  | nil => simpa [count] using finish p d i U hu
  | cons x V ih =>
    have hx := hv x List.mem_cons_self
    have hv' : Good V := fun y hy => hv y (List.mem_cons_of_mem _ hy)
    have hu' : Good (U ++ [x]) := by
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hu y hy
      · exact hx
    rcases hx with rfl | rfl
    · refine Later.trans (eat1 p d i U V hu) ?_
      simpa [count, List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using ih (i+1) (U ++ [1]) hu' hv'
    · refine Later.trans (eat2 p d i U V) ?_
      simpa [count, List.count_cons] using ih i (U ++ [2]) hu' hv'

theorem expand (p d : Nat) (V : W) (h : Good V) :
    Later M (R A [3] (rep p 1 ++ [1,2] ++ rep d 1 ++ [2] ++ V))
      (R A [3] (rep p 1 ++ rep (count V + 3) 2 ++ rep d 1 ++ [1] ++ V)) := by
  have hloop := traverse p d 0 [] V (by simp [Good]) h
  have hrun := Later.trans (start p d V) hloop
  unfold outWord at hrun
  rw [rep_succ' d 1] at hrun
  simpa only [List.append_assoc, Nat.zero_add, List.nil_append, List.cons_append] using hrun

end Seven

#print axioms Seven.pop
#print axioms Seven.single
#print axioms Seven.expand
