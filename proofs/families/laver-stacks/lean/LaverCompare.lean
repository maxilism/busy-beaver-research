-- maxilism | CC BY 4.0 for original contributions
import LaverRoots
import LaverSmall
import LaverReduce

namespace LaverStacks

theorem frame (T : Family) : Frame T := ⟨last T, reduce T⟩

variable (T : Family) {n : Nat}

theorem anchors (hn : 5 ≤ n) :
    F T n 1 2 = 4 ∧ F T n 2 2 = 4 ∧ F T n 3 2 = 4 ∧ F T n 4 2 = 3 ∧
    F T n 4 3 = 4 ∧ 5 ≤ F T n 5 2 := by
  obtain ⟨u1,u2,u3,u4,u5,u6⟩ := small T
  have cut {a r : Nat} (h : InRow 5 a) (g : r ≤ 5) := (frame T).restrictF hn h g
  rw [cut (by unfold InRow; decide : InRow 5 1) (by decide)] at u1
  rw [cut (by unfold InRow; decide : InRow 5 2) (by decide)] at u2
  rw [cut (by unfold InRow; decide : InRow 5 3) (by decide)] at u3
  rw [cut (by unfold InRow; decide : InRow 5 4) (by decide)] at u4 u5
  rw [cut (by unfold InRow; decide : InRow 5 5) (by decide)] at u6
  omega

theorem common (hn : 5 ≤ n) : F T n 2 4 = F T n 1 4 ∧ F T n 3 4 = F T n 1 4 ∧
    F T n 4 4 = F T n 1 4 ∧ F T n 5 3 = F T n 1 4 := by
  obtain ⟨u1,u2,u3,u4,_,_⟩ := anchors T hn
  have g : 32 ≤ 2^n := (inPow hn).2
  have s (a : Nat) (h : 1 ≤ a) (h' : a ≤ 4) :=
    (frame T).succF h (by omega : a < 2^n) (by omega : 2 ≤ n)
  have e1 := s 1 (by decide) (by decide)
  have e2 := s 2 (by decide) (by decide)
  have e3 := s 3 (by decide) (by decide)
  have e4 := s 4 (by decide) (by decide)
  rw [u1] at e1
  rw [u1,u2] at e2
  rw [u1,u3] at e3
  rw [u1,u4] at e4
  exact ⟨e1, e2.trans e1, e3.trans (e2.trans e1), e4.trans (e3.trans (e2.trans e1))⟩

theorem common_next (hn : 5 ≤ n) : F T n 4 (F T n 1 4) = F T n 1 (F T n 1 4) := by
  obtain ⟨u2,u3,_,_⟩ := common T hn
  have g : 32 ≤ 2^n := (inPow hn).2
  have s (a : Nat) (h : 1 ≤ a) (h' : a ≤ 4) :=
    (frame T).succF h (by omega : a < 2^n) (by omega : 4 ≤ n)
  have e1 := s 1 (by decide) (by decide)
  have e2 := s 2 (by decide) (by decide)
  have e3 := s 3 (by decide) (by decide)
  rw [u2] at e2
  rw [u3] at e3
  exact e3.trans (e2.trans e1)

/-- Four 6s followed by 5,4 have precisely the threshold of 1 ⋆ 16. -/
theorem seven_value (hn : 5 ≤ n) : testV T n 5 = F T n 1 4 := by
  obtain ⟨_,_,_,u4,_,u6⟩ := anchors T hn
  have g : 3 ≤ n := by omega
  rw [(frame T).test_formula g (in5 g) (by omega),
      (frame T).ldF (in5 g) (in4 g) (by omega : 2 ≤ n), u4]
  exact (common T hn).2.2.2

end LaverStacks

#print axioms LaverStacks.frame
#print axioms LaverStacks.anchors
#print axioms LaverStacks.common
#print axioms LaverStacks.common_next
#print axioms LaverStacks.seven_value
