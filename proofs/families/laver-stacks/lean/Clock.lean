-- maxilism | CC BY 4.0 for original contributions
import StackEval

/- Lower bounds for hzyhhzy's ordered Laver stack algorithm. On rows near
   N, unfolding a pair (a,a) produces enough copies of a+1 to evaluate
   at least two pairs (a+1,a+1) in succession. -/
namespace LaverStacks

private theorem Valid.copies {x : Nat} {t : Stack} (ht : Valid x t) (hx : 4 ≤ x)
    (k : Nat) : Valid x (List.replicate k x ++ t) := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Valid]
    exact ⟨hx, Nat.le_refl _, ih⟩

namespace Table

variable {N : Nat} (A : Table N)

private theorem same {x : Nat} (hx : 4 ≤ x) (hxN : x ≤ N) :
    x ≤ A.op x x ∧ A.op x x ≤ N := by
  by_cases h : x = N
  · subst x; rw [A.top N (by omega) (Nat.le_refl _)]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  obtain ⟨hlo, hhi⟩ := A.bounds x x (by omega) (by omega) (by omega) hxN
  exact ⟨Nat.le_of_lt hlo, hhi⟩

private theorem iter {a : Nat} (ha : 4 ≤ a) (hlt : a < N) (b : Nat) (hb : b < N) :
    A.op a (b+1) = (List.replicate b (a+1)).foldl A.op (a+1) := by
  induction b with
  | zero => exact A.first a (by omega) hlt
  | succ b ih =>
    rw [A.next a (b+1) (by omega) hlt (by omega) hb, ih (by omega),
      List.replicate_succ', List.foldl_append]
    rfl

end Table

variable {σ : Type} {later : σ → σ → Prop} {stop : σ → Prop}
  {cfg : Nat → Stack → σ} {root : Stack} {N : Nat}

private def Cost (r : σ → σ → Prop) (m : Nat) (s t : σ) : Prop :=
  ∃ k, m ≤ k ∧ Chain r k s t

private def PairCost (r : σ → σ → Prop) (f : Nat → Stack → σ) (A : Table N) (x m : Nat) : Prop :=
  ∀ t, Valid x t → Cost r m (f N (x::x::t)) (f N (A.op x x::t))

namespace Spec
variable (hs : Spec later stop cfg root)

include hs in
/-- With k further copies of x, starting from accumulator y ≥ x, a costly
    pair (x,x) is guaranteed if k ≥ N-y+2. Each ordinary pair strictly
    increases the accumulator, so it takes at most N-y copies to reach N.
    Then popping N reveals at least two copies. When y=x already, only one
    further copy is needed. With budget 0 this also supplies a plain fold. -/
private theorem copiesCost (A : Table N) (hN : 8 ≤ N) {x m : Nat}
    (hx : 4 ≤ x) (hxN : x ≤ N) (rich : PairCost later cfg A x m)
    (t : Stack) (ht : Valid x t) (y k budget : Nat) (hy : x ≤ y) (hyN : y ≤ N)
    (need : budget = 0 ∨ budget = m ∧ (N-y+2 ≤ k ∨ y = x ∧ 1 ≤ k)) :
    Cost later budget (cfg N (y::(List.replicate k x ++ t)))
      (cfg N ((List.replicate k x).foldl A.op y::t)) := by
  induction k generalizing y budget with
  | zero => exact ⟨0, by omega, .nil _⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.foldl_cons]
    by_cases hyx : y = x
    · subst y
      obtain ⟨hlo, hhi⟩ := A.same hx hxN
      obtain ⟨i, hi, c⟩ := rich _ (ht.copies hx k)
      obtain ⟨j, _, d⟩ := ih (A.op x x) 0 hlo hhi (.inl rfl)
      exact ⟨i+j, by omega, c.join d⟩
    have hnext : x ≤ A.op y x ∧ A.op y x ≤ N ∧
        (budget = 0 ∨ budget = m ∧ (N-A.op y x+2 ≤ k ∨ A.op y x = x ∧ 1 ≤ k)) := by
      by_cases h : y = N
      · subst y; rw [A.top x (by omega) hxN]; omega
      obtain ⟨hlo, hhi⟩ := A.bounds y x (by omega) (by omega) (by omega) hxN
      omega
    obtain ⟨i, c⟩ := hs.pair A hN y x _ hyN hx hy (ht.copies hx k)
    obtain ⟨j, hj, d⟩ := ih (A.op y x) budget hnext.1 hnext.2.1 hnext.2.2
    exact ⟨i+1+j, by omega, c.join d⟩

include hs in
private theorem stepCost (A : Table N) (hN : 8 ≤ N) {a m : Nat} (ha : 4 ≤ a) (hlt : a < N)
    (rich : PairCost later cfg A (a+1) m) {budget : Nat}
    (need : budget ≤ m ∨ N+2 ≤ 2*a ∧ budget ≤ m*2) : PairCost later cfg A a budget := by
  intro t ht
  let k := a-2
  have hk : k+2 = a := by unfold k; omega
  have hrep : List.replicate a (a+1) ++ t =
      (a+1)::(a+1)::(List.replicate k (a+1) ++ t) := by
    exact congrArg (fun b => List.replicate b (a+1) ++ t) hk.symm |>.trans (by
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append])
  have hop : A.op a a = (List.replicate k (a+1)).foldl A.op (A.op (a+1) (a+1)) := by
    have e := A.iter ha hlt (k+1) (by omega)
    rw [hk, List.replicate_succ, List.foldl_cons] at e
    exact e
  have hvt := ht.raise (Nat.le_succ a)
  have he := hs.expand N a a t hN hlt ha (Nat.le_refl _) ht
  rw [hrep] at he
  obtain ⟨i, hi, c⟩ := rich _ (hvt.copies (by omega) k)
  obtain ⟨hlo, hhi⟩ := A.same (x := a+1) (by omega) hlt
  have enough : budget - m = 0 ∨ budget - m ≤ m ∧ N-A.op (a+1) (a+1)+2 ≤ k := by
    by_cases h : a+1 = N
    · omega
    have hstrict := (A.bounds (a+1) (a+1) (by omega) (by omega) (by omega) hlt).1
    omega
  let extra := if budget ≤ m then 0 else m
  have hext : budget ≤ m + extra ∧
      (extra = 0 ∨ extra = m ∧ N-A.op (a+1) (a+1)+2 ≤ k) := by
    unfold extra; split <;> omega
  obtain ⟨j, hj, d⟩ := hs.copiesCost A hN (by omega) hlt rich t hvt _ k extra hlo hhi
    (by rcases hext.2 with h|⟨e, h⟩; exact .inl h; exact .inr ⟨e, .inl h⟩)
  rw [hop]
  exact ⟨i+j+1, by omega, .cons he (c.join d)⟩

include hs in
/-- The doubling can be propagated through any final d rows satisfying
    2*d+2 ≤ N. Below those rows, use at least one copy of the next pair. -/
private theorem powerCost (A : Table N) (hN : 8 ≤ N) (a d : Nat) (ha : 4 ≤ a)
    (hgap : a+d ≤ N) (hd : 2*d+2 ≤ N) : PairCost later cfg A a (2^d) := by
  generalize he : N-a = gap
  induction gap using Nat.strongRecOn generalizing a d with
  | ind gap ih =>
    cases d with
    | zero =>
      intro t ht
      obtain ⟨i, c⟩ := hs.pair A hN a a t (by omega) ha (Nat.le_refl _) ht
      exact ⟨i+1, by simp, c⟩
    | succ d =>
      by_cases h : N+2 ≤ 2*a
      · have rich := ih (N-(a+1)) (by omega) (a+1) d (by omega) (by omega) (by omega) rfl
        exact hs.stepCost A hN ha (by omega) rich (.inr ⟨h, by rw [Nat.pow_succ]; exact Nat.le_refl _⟩)
      have rich := ih (N-(a+1)) (by omega) (a+1) (d+1) (by omega) (by omega) hd rfl
      exact hs.stepCost A hN ha (by omega) rich (.inl (Nat.le_refl _))

include hs in
theorem longPair (A : Table N) (hN : 8 ≤ N) (a d : Nat) (ha : 4 ≤ a)
    (hgap : a+d ≤ N) (hd : 2*d+2 ≤ N) (t : Stack) (ht : Valid a t) :
    ∃ k, 2^d ≤ k ∧ Chain later k (cfg N (a::a::t)) (cfg N (A.op a a::t)) :=
  hs.powerCost A hN a d ha hgap hd t ht

/-- For a winning order n ≥ 4 use d = 2^(n-1)-1 in the pair bound.
    Both initial stacks begin with a repeated value at most 6. -/
theorem winLong {a : Nat} {t : Stack} (run : Spec later stop cfg (a::a::t))
    (T : Family) (hv : Valid 8 (a::a::t)) (ha : a ≤ 6) {n : Nat} (h4 : 4 ≤ n)
    (hw : Wins T (a::a::t) n) :
    ∃ k s, 2^(2^(n-1)-1) ≤ k ∧ Chain later k (cfg 8 (a::a::t)) s ∧ stop s := by
  obtain ⟨hn, hit, miss⟩ := hw
  obtain ⟨i, _, c⟩ := run.drive T hv (by simp) hn miss
  have h16 : 16 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (by decide) h4
  have hN : 8 ≤ 2^n := by omega
  have he : 2^(n-1) * 2 = 2^n := by
    rw [← Nat.pow_succ]; exact congrArg (2^·) (by omega)
  rw [Valid, Valid] at hv
  obtain ⟨ha4, _, _, _, ht⟩ := hv
  obtain ⟨j, hj, d⟩ := run.longPair (T n) hN a (2^(n-1)-1) ha4 (by omega) (by omega) t ht
  obtain ⟨hx, hxN⟩ := (T n).bounds a a (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hlo, hhi, l, _, e⟩ := run.fold (T n) hN _ t (by omega) hxN (ht.raise (Nat.le_of_lt hx))
  unfold Hit at hit
  rw [List.foldl_cons, (T n).top a (by omega) (by omega), List.foldl_cons] at hit
  exact ⟨i+j+l, _, by omega, (c.join d).join e, run.single (2^n) _ hN hlo (by omega)⟩

end Spec
end LaverStacks

#print axioms LaverStacks.Spec.longPair
#print axioms LaverStacks.Spec.winLong
