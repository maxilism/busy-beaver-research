import RankSix

/- The terminal run of rank-one rewrites, obtained by the same recursive
   normalization as Recursion.blocks. -/
namespace Suffix
open Recursion Recursion.Cfg

def terminalBase : Word := us (ranks edge 1) 2

def seed (j p : Nat) : Cfg := run (ranks (units edge p) (RankSix.rank j)) 0

def stripStart (w : Word) (rank len : Nat) : Cfg :=
  run (ranks (units (ranks w (rank-1)) len) 1) 0

theorem iter_last (g : Nat → Nat) (m t : Nat) :
    iter g (m+1) t = g (iter g m t) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => exact ih (g t)

theorem before_strip (k m : Nat) (w : Word) :
    ∃ L, 0 < L ∧ Reach (run (ranks (units w (m+1)) (k+1)) 0)
      (stripStart w (k+1) L) ∧ iter (f 1) L 0 = iter (f (k+1)) (m+1) 0 := by
  induction k generalizing m w with
  | zero =>
    exact ⟨m+1, Nat.zero_lt_succ _, by simp [stripStart, Reach.refl], rfl⟩
  | succ k ih =>
    let t := iter (f (k+2)) m 0
    have early := blocks (k+2) m (units w 1) 0
    have early' : Reach (run (ranks (units w (m+1)) (k+2)) 0)
        (run (ranks (units w 1) (k+2)) t) := by
      simpa only [units_add, Nat.add_comm 1 m] using early
    have step := Reach.raise w (k+1) t
    obtain ⟨L, hp, path, eq⟩ := ih (2*t+1) (ranks w 1)
    refine ⟨L, hp, ?_, ?_⟩
    · have extension := early'.trans (step.trans path)
      simpa only [stripStart, Nat.add_one_sub_one, ranks_add, Nat.add_comm 1 k]
        using extension
    · rw [iter_last (f (k+2)) m 0]
      exact eq

theorem phase_entry (j p : Nat) :
    Reach (seed j p)
      (run (ranks (units terminalBase (2*RankSix.first j p+2)) (4*RankSix.middle j p)) 0) := by
  let x := RankSix.first j p
  let y := RankSix.middle j p
  have h₁ := blocks (RankSix.rank j) p edge 0
  change Reach (seed j p) (run (ranks edge (RankSix.rank j)) x) at h₁
  have fb₁ := Reach.feedback (RankSix.rank j) x (by unfold RankSix.rank; omega)
  rw [show 2*RankSix.rank j+8 = 4*(j+3) by unfold RankSix.rank; omega] at fb₁
  have h₂ := blocks (4*x) (j+3) (ranks edge 1) 0
  rw [ranks_add, Nat.add_comm 1 (4*x)] at h₂
  change Reach _ (run (ranks edge (4*x+1)) y) at h₂
  have fb₂ := Reach.feedback (4*x+1) y (by omega)
  have path := h₁.trans (fb₁.trans (h₂.trans fb₂))
  change Reach (seed j p) (run (ranks (units terminalBase (2*x+2)) (4*y)) 0)
  simpa only [terminalBase, units, us_add, show 2+4*(2*x+2) = 2*(4*x+1)+8 by omega]
    using path

theorem final_strip (j p : Nat) :
    ∃ L, 0 < L ∧
      Reach (seed j p) (stripStart terminalBase (4*RankSix.middle j p) L) ∧
      iter (f 1) L 0 = RankSix.last j p := by
  let x := RankSix.first j p
  let r := 4*RankSix.middle j p
  have hr : 0 < r := by dsimp [r]; have := RankSix.middle_pos j p; omega
  have h := before_strip (r-1) (2*x+1) terminalBase
  rw [show r-1+1 = r by omega] at h
  obtain ⟨L, hp, path, eq⟩ := h
  exact ⟨L, hp, (phase_entry j p).trans path, eq⟩

theorem published_strip :
    ∃ L, 0 < L ∧
      Reach (seed 27 2) (stripStart terminalBase (4*RankSix.middle 27 2) L) ∧
      iter (f 1) L 0 = RankSix.last 27 2 := final_strip 27 2

theorem iter_zero (m t : Nat) : iter (f 0) m t = t+m := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [iter, ih]
    change t+1+m=t+(m+1)
    omega

theorem f_one (t : Nat) : f 1 t = 2*t+2 := by
  change iter (f 0) (2*t+2) 0 = _
  rw [iter_zero, Nat.zero_add]

theorem strip_value (L : Nat) : iter (f 1) L 0 + 2 = 2^(L+1) := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [iter_last, f_one, Nat.pow_succ, ← ih]
    omega

theorem strip_length_unique {L M : Nat} (h : iter (f 1) L 0 = iter (f 1) M 0) : L = M := by
  have eq : 2^(L+1) = 2^(M+1) := by rw [← strip_value, ← strip_value, h]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq.symm)
  omega

/-- Exactly one rank-one raise, followed by rank-zero register bookkeeping. -/
theorem strip_step (w : Word) (m n : Nat) :
    Reach (run (ranks (units w (m+1)) 1) n)
      (run (ranks (units w m) 1) (2*n+2)) := by
  have h := Reach.raise (units w m) 0 n
  have rest := blocks 0 (2*n+2) (ranks (units w m) 1) 0
  simpa only [ranks_zero, units_add, iter_zero, Nat.zero_add] using h.trans rest

/-- Configurations at every rank-one boundary are met in their indicated order. -/
theorem strip_segment (w : Word) (L i j : Nat) (hij : i ≤ j) (hj : j ≤ L) :
    Reach (run (ranks (units w (L-i)) 1) (iter (f 1) i 0))
      (run (ranks (units w (L-j)) 1) (iter (f 1) j 0)) := by
  induction hij with
  | refl => exact .refl _
  | @step j _ ih =>
    have step := strip_step w (L-(j+1)) (iter (f 1) j 0)
    rw [show L-(j+1)+1 = L-j by omega] at step
    rw [iter_last, f_one]
    exact (ih (by omega)).trans step

theorem strip_mass (L : Nat) : 2*L ≤ iter (f 1) L 0 := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [iter_last, f_one]
    omega

private theorem iter_gain (g : Nat → Nat) (d : Nat) (hg : ∀ t, t+d ≤ g t)
    (m x : Nat) : x+m*d ≤ iter g m x := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [iter, Nat.succ_mul]
    have := ih (g x)
    have := hg x
    omega

/-- The final trailing register dominates the rank, including for the published seed. -/
theorem rank_gain (k x : Nat) : x+(k+1) ≤ f k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have bound := iter_gain (f k) (k+1) ih (2*x+2) 0
    change x+(k+2) ≤ iter (f k) (2*x+2) 0
    simp only [Nat.zero_add, Nat.mul_succ, Nat.add_mul] at bound
    omega

theorem final_rank_le (j p : Nat) : 4*RankSix.middle j p ≤ RankSix.last j p := by
  have h := rank_gain (4*RankSix.middle j p+1) (RankSix.first j p)
  change _ ≤ f (4*RankSix.middle j p+1) (RankSix.first j p)
  omega

#print axioms published_strip
#print axioms strip_value
#print axioms strip_step
#print axioms strip_segment
#print axioms final_rank_le

end Suffix
