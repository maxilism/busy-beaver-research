-- maxilism | CC BY 4.0
import ThirteenCold
import ThirteenSweep
import ThirteenCore
import ThirteenHot

/- Assemble a run on the literal binary table from any zero-residual hot path.
   The tape left of the guard is the startup debris, in nearest-first order. -/
namespace Thirteen
open SafeL SafeL.HotB Deep.Seed
open SafeL.HotB.Transfer33b (anchor Binary ScoreAt OnesAt view_stack blankBoard
  zero_board score_strip)
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem tallyBoard (x : Int) (l r : Band) (b : Binary (anchor x (R 32 l r))) :
    OnesAt (anchor x (R 32 l r)) (Score.nz l + Score.nz r) := by
  apply ScoreAt.ones _ b
  have v := view_stack (x - l.length) 32 l r
  rw [show x-(l.length:Int)+l.length = x by omega] at v
  unfold anchor
  rw [v]
  have a := score_strip (x - l.length) x 32 (l.reverse ++ r)
  rw [Score.nz_append, Score.nz_reverse] at a
  exact a

def time (u : List Nat) (m : Nat) := 2448 + m + sweepTime u

structure Result (u : List Nat) (m : Nat) : Prop where
  path : Hot u m
  actual : ∃ b, Walk physical (time u m) blankBoard b ∧ b.q = 32 ∧
    next physical b = none ∧ OnesAt b (3*u.length+16) ∧
    ∀ n c, Walk physical n blankBoard c → next physical c = none →
      n = time u m ∧ c = b
  bound : 3*u.length+16 ≤ time u m

theorem complete : ∃ u m, Result u m := by
  obtain ⟨u,m,h⟩ := hotRun
  have hot := Thirteen.lift (h.ending debris) (by change 5 ≤ 14; decide)
  obtain ⟨l,r,j,mass⟩ := sweep u h.pos debris
  have run : Reach physical (time u m) (cold 4 121) (R 32 l r) :=
    (startup.join hot).join j
  obtain ⟨x,w⟩ := run 0
  unfold cold at w
  rw [zero_board] at w
  have clean := Thirteen.binary w (fun _ => by change 0 < 2; decide) (Nat.zero_le 32)
  have score := tallyBoard x l r clean
  have count : Score.nz l + Score.nz r = 3*u.length+16 := by
    rw [mass,show Score.nz debris = 12 by rfl]
    omega
  rw [count] at score
  have stop : next physical (anchor x (R 32 l r)) = none := by rfl
  exact ⟨u,m,h,⟨_,w,rfl,stop,score,fun _ _ a b => a.unique w b stop⟩,scoreBound w score⟩

#print axioms complete
end Thirteen
