-- maxilism | CC BY 4.0
import BudDrain
import BudLiteral
import BudLift
import BudHeat33b
import NewEnd

namespace Bud
open SafeL SafeL.HotB Deep.Seed
open SafeL.HotB.Transfer33b (anchor Binary ScoreAt OnesAt view_stack blankBoard
  zero_board score_strip)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

theorem two {a b : List Nat} (c : SinglePath.Chain a b) : a.take 2 = b.take 2 := by
  induction c with
  | done => rfl
  | more h _ ih =>
    rw [←ih]
    cases h with
    | mk pre ys _ lo _ =>
      have long : 2 ≤ (pre++ys).length := by rw [List.length_append]; omega
      rw [List.take_append_of_le_length long, List.take_append_of_le_length long]

theorem leading {u : List Nat} (h : Finish u) : ∃ v, u = 1::1::v := by
  have a := two h.path
  have z := h.size
  rw [List.take_append_of_le_length (by omega : 2 ≤ u.length)] at a
  have q : [1,1] = u.take 2 := a
  exact ⟨u.drop 2, by rw [←List.take_append_drop 2 u, ←q]; rfl⟩

def tally (u : List Nat) := Score.sum u + 3*u.length + 41
def time (u : List Nat) (m : Nat) :=
  465 + (m + SafeL.Bud.RightTime.terminalCost u + 2) + (6*Score.sum u+27*u.length+2770)
theorem tallyBoard (x : Int) (l r : Band) (b : Binary (anchor x (R 31 l r))) :
    OnesAt (anchor x (R 31 l r)) (Score.nz l + Score.nz r) := by
  apply ScoreAt.ones _ b
  have v := view_stack (x - l.length) 31 l r
  rw [show x-(l.length:Int)+l.length = x by omega] at v
  unfold anchor
  rw [v]
  have a := score_strip (x - l.length) x 31 (l.reverse ++ r)
  rw [Score.nz_append, Score.nz_reverse] at a
  exact a

structure Result (u : List Nat) (m : Nat) : Prop where
  source : Finish u
  actual : ∃ b, Walk physical (time u m) blankBoard b ∧ b.q = 31 ∧
    next physical b = none ∧ OnesAt b (tally u) ∧
    ∀ n c, Walk physical n blankBoard c → next physical c = none →
      n = time u m ∧ c = b
  bound : tally u ≤ time u m

theorem realize {u : List Nat} (h : Finish u) : ∃ m, Result u m := by
  obtain ⟨m,p⟩ := SafeL.Bud.Slim.run h.path
  have even := h.even
  have z := SafeL.Bud.PickTime.endTime [0] u (u.length+1) h.pos (by omega) (by omega)
  rw [show u.length+1-u.length=1 by omega, Score.bare u 1 (by decide) h.bound] at z
  have hot := lift (((p [0]).join z).join (SafeL.Bud.Slim.close [] u)) (by change 5 ≤ 14; decide)
  obtain ⟨l,r,j,mass⟩ := terminal u (leading h) (by have := h.size; omega)
  have run : Reach physical (time u m) (cold 10 32) (R 31 l r) :=
    (startup.join hot).join j
  obtain ⟨x,w⟩ := run 0
  unfold cold at w
  rw [zero_board] at w
  have clean := binary w (fun _ => by change 0 < 2; decide) (Nat.zero_le 31)
  have score := tallyBoard x l r clean
  rw [mass] at score
  have stop : next physical (anchor x (R 31 l r)) = none := by rfl
  refine ⟨m,h,⟨_,w,rfl,stop,score,fun _ _ a b => a.unique w b stop⟩,?_⟩
  unfold tally time
  omega

theorem complete : ∃ u m, Result u m := by
  obtain ⟨u,q⟩ := drain
  exact ⟨u,realize q⟩

#print axioms complete
#print Result
end Bud
