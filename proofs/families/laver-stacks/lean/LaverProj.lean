-- maxilism | CC BY 4.0 for original contributions
import StackBase

namespace LaverStacks

/-- Fold two adjacent blocks of positive representatives onto the first one. -/
def down (N a : Nat) := if a ≤ N then a else a - N

private theorem downBounds {N a : Nat} (ha : 1 ≤ a) (hA : a ≤ N*2) :
    1 ≤ down N a ∧ down N a ≤ N := by
  unfold down
  split <;> omega

private def cyc (N a : Nat) := if a = N then 1 else a+1

private theorem downStep {N a : Nat} (ha : 1 ≤ a) (hA : a < N*2) :
    down N (a+1) = cyc N (down N a) := by
  unfold cyc down
  split <;> split <;> split <;> omega

private theorem cycFirst {N : Nat} (A : Table N) (a : Nat) (ha : 1 ≤ a) (hA : a ≤ N) :
    A.op a 1 = cyc N a := by
  unfold cyc
  split
  · subst a; exact A.top 1 (by omega) (by omega)
  · exact A.first a ha (by omega)

private theorem cycNext {N : Nat} (A : Table N) (l : ∀ i, 1 ≤ i → i ≤ N → A.op i N = N)
    (a b : Nat) (ha : 1 ≤ a) (hA : a ≤ N) (hb : 1 ≤ b) (hB : b ≤ N) :
    A.op (A.op a b) (cyc N a) = A.op a (cyc N b) := by
  by_cases he : a = N
  · subst a
    have hn : cyc N N = 1 := by simp [cyc]
    rw [hn, A.top b hb hB, cycFirst A b hb hB, A.top]
    all_goals unfold cyc; split <;> omega
  have hs : cyc N a = a+1 := ite_eq_right he
  rw [hs]
  unfold cyc
  split
  · subst b
    rw [l a ha hA, A.top (a+1) (by omega) (by omega), A.first a ha (by omega)]
  · exact (A.next a b ha (by omega) hb (by omega)).symm

private theorem project {N : Nat} (A : Table N) (B : Table (N*2))
    (l : ∀ i, 1 ≤ i → i ≤ N → A.op i N = N)
    (a b : Nat) (ha : 1 ≤ a) (hA : a ≤ N*2) (hb : 1 ≤ b) (hB : b ≤ N*2) :
    down N (B.op a b) = A.op (down N a) (down N b) := by
  induction hk : N*2 - a using Nat.strongRecOn generalizing a b with
  | ind k ih =>
    have da := downBounds ha hA
    by_cases he : a = N*2
    · subst a
      have db := downBounds hb hB
      have ht : down N (N*2) = N := by unfold down; split <;> omega
      rw [B.top b hb hB, ht, A.top (down N b) db.1 db.2]
    induction b with
    | zero => omega
    | succ b ihb =>
      by_cases hb0 : b = 0
      · subst b
        have ho : down N 1 = 1 := ite_eq_left (by omega)
        rw [B.first a ha (by omega), downStep ha (by omega), ho, cycFirst A _ da.1 da.2]
      have hb' : 1 ≤ b := by omega
      have hB' : b < N*2 := by omega
      have db := downBounds hb' (Nat.le_of_lt hB')
      have hc := B.bounds a b ha (by omega) hb' (by omega)
      rw [B.next a b ha (by omega) hb' hB']
      have p := ih (N*2-B.op a b) (by omega) (B.op a b) (a+1) (by omega) hc.2 (by omega) (by omega) rfl
      rw [p, ihb hb' (by omega), downStep ha (by omega), downStep hb' hB']
      exact cycNext A l _ _ da.1 da.2 db.1 db.2

private theorem shifted {M : Nat} (B : Table M) {a : Nat} (ha : 1 ≤ a) (hA : a < M)
    (b c : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : B.op a b = B.op a c)
    (d : Nat) (hB : b+d ≤ M) (hC : c+d ≤ M) : B.op a (b+d) = B.op a (c+d) := by
  induction d with
  | zero => exact he
  | succ d ih =>
    change B.op a (b+d+1) = B.op a (c+d+1)
    rw [B.next a (b+d) ha hA (by omega) (by omega),
        B.next a (c+d) ha hA (by omega) (by omega), ih (by omega) (by omega)]

private theorem reset {M : Nat} (B : Table M) {a : Nat} (ha : 1 ≤ a) (hA : a < M)
    (b : Nat) (hb : 1 ≤ b) (ht : B.op a b = M)
    (d : Nat) (hd : 1 ≤ d) (hD : b+d ≤ M) : B.op a (b+d) = B.op a d := by
  cases d with
  | zero => omega
  | succ d =>
    have h : B.op a (b+1) = B.op a 1 := by
      rw [B.next a b ha hA hb (by omega), ht, B.top (a+1) (by omega) (by omega), B.first a ha hA]
    rw [show b+d.succ = b+1+d by omega, show d+1 = 1+d by omega]
    exact shifted B ha hA (b+1) 1 (by omega) (by omega) h d (by omega) (by omega)

private theorem doubleLast {N : Nat} (A : Table N) (B : Table (N*2))
    (l : ∀ i, 1 ≤ i → i ≤ N → A.op i N = N)
    (a : Nat) (ha : 1 ≤ a) (hA : a ≤ N*2) : B.op a (N*2) = N*2 := by
  by_cases he : a = N*2
  · subst a; exact B.top _ ha hA
  have hlt : a < N*2 := by omega
  have hp : ∀ j, 1 ≤ j → j ≤ N*2 → down N j = N → B.op a j = N ∨ B.op a j = N*2 := by
    intro j hj hJ hjn
    have da := downBounds ha hA
    have q := project A B l a j ha hA hj hJ
    rw [hjn, l _ da.1 da.2] at q
    unfold down at q
    split at q <;> omega
  rcases hp N (by omega) (by omega) (by simp [down]) with h1 | h1
  · rcases hp (N*2) (by omega) (by omega) (by unfold down; split <;> omega) with h2 | h2
    · -- Both endpoints N and 2N give N. The row would have to increase on the whole interval.
      suffices ∀ j, j ≤ N → N+j ≤ B.op a (N+j) by
        have hg := this N (Nat.le_refl _)
        rw [show N+N = N*2 by omega, h2] at hg
        omega
      intro j hJ
      induction j with
      | zero => exact Nat.le_of_eq h1.symm
      | succ j ih =>
        have hg := ih (by omega)
        change N+j+1 ≤ B.op a (N+j+1)
        have low : B.op a (N+j) < N*2 := by
          have bd := B.bounds a (N+j) ha hlt (by omega) (by omega)
          by_cases ht : B.op a (N+j) = N*2
          · -- A reset at N+j forces N-j and N to agree, hence N and N+j agree too.
            have r := reset B ha hlt (N+j) (by omega) ht (N-j) (by omega) (by omega)
            rw [show N+j+(N-j) = N*2 by omega, h2] at r
            have f := shifted B ha hlt (N-j) N (by omega) (by omega) (r.symm.trans h1.symm)
              j (by omega) (by omega)
            rw [show N-j+j = N by omega] at f
            omega
          · omega
        rw [B.next a (N+j) ha hlt (by omega) (by omega)]
        exact Nat.lt_of_le_of_lt hg (B.bounds _ (a+1) (by omega) low (by omega) (by omega)).1
    · exact h2
  · have r := reset B ha hlt N (by omega) h1 N (by omega) (by omega)
    rw [show N+N = N*2 by omega, h1] at r
    exact r

theorem last (T : Family) (n a : Nat) (ha : 1 ≤ a) (hA : a ≤ 2^n) :
    (T n).op a (2^n) = 2^n := by
  induction n generalizing a with
  | zero =>
    have h : a = 2^0 := Nat.le_antisymm hA ha
    subst a
    exact (T 0).top _ ha hA
  | succ n ih => exact doubleLast (T n) (T (n+1)) ih a ha hA

theorem proj (T : Family) (n a b : Nat) (ha : 1 ≤ a) (hA : a ≤ 2^(n+1))
    (hb : 1 ≤ b) (hB : b ≤ 2^(n+1)) :
    down (2^n) ((T (n+1)).op a b) = (T n).op (down (2^n) a) (down (2^n) b) :=
  project (T n) (T (n+1)) (last T n) a b ha hA hb hB

end LaverStacks

#print axioms LaverStacks.last
#print axioms LaverStacks.proj
