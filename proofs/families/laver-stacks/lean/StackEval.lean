-- maxilism | CC BY 4.0 for original contributions
import StackBase

/- hzyhhzy's ordered stack algorithm for Laver tables. We count only
   completed macro moves, not the physical steps used to implement them. -/
namespace LaverStacks

variable {σ : Type} {later : σ → σ → Prop} {stop : σ → Prop}
  {cfg : Nat → Stack → σ} {root : Stack}

theorem Chain.join {a b c : σ} {i j : Nat}
    (x : Chain later i a b) (y : Chain later j b c) : Chain later (i+j) a c := by
  induction x with
  | nil => simpa only [Nat.zero_add] using y
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih y)

theorem Valid.raise {a b : Nat} {t : Stack} (ht : Valid a t) (h : a ≤ b) : Valid b t := by
  cases t with
  | nil => exact True.intro
  | cons x xs =>
    rw [Valid] at ht ⊢
    exact ⟨ht.1, Nat.le_trans ht.2.1 h, ht.2.2⟩

namespace Spec

variable (hs : Spec later stop cfg root)

/-- The left argument of the recursive multiply increases strictly.
    The inner induction reduces a run from its left end, with an arbitrary
    smaller suffix. Crucially a result of N is left on the stack. -/
private theorem runCopies {N a : Nat} (A : Table N) (ha : 4 ≤ a) (hlt : a < N)
    (grow : ∀ x y t, a < x → x ≤ N → 4 ≤ y → y ≤ x → Valid y t →
      ∃ k, Chain later (k+1) (cfg N (x::y::t)) (cfg N (A.op x y::t)))
    (b : Nat) (t : Stack) (hb : 1 ≤ b) (hbN : b ≤ N) (ht : Valid (a+1) t) :
    ∃ k, Chain later k (cfg N (List.replicate b (a+1) ++ t)) (cfg N (A.op a b::t)) := by
  induction b generalizing t with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst b
      rw [A.first a (by omega) hlt, List.replicate_one, List.singleton_append]
      exact ⟨0, .nil _⟩
    have hb' : 1 ≤ b := by omega
    have hN : b < N := by omega
    obtain ⟨hx, hxN⟩ := A.bounds a b (by omega) hlt hb' (by omega)
    obtain ⟨i, c⟩ := ih ((a+1)::t) hb' (by omega) (by
      rw [Valid]; exact ⟨by omega, Nat.le_refl _, ht⟩)
    obtain ⟨j, d⟩ := grow (A.op a b) (a+1) t hx hxN (by omega) hx ht
    rw [List.replicate_succ', List.append_assoc, List.singleton_append,
      A.next a b (by omega) hlt hb' hN]
    exact ⟨_, c.join d⟩

include hs in
/-- Evaluate one top pair by strong induction on N-a. -/
theorem pair {N : Nat} (A : Table N) (hN : 8 ≤ N)
    (a b : Nat) (t : Stack) (ha : a ≤ N) (hb : 4 ≤ b) (hle : b ≤ a) (ht : Valid b t) :
    ∃ k, Chain later (k+1) (cfg N (a::b::t)) (cfg N (A.op a b::t)) := by
  generalize he : N - a = d
  induction d using Nat.strongRecOn generalizing a b t with
  | ind d ih =>
    by_cases h : a = N
    · subst a
      rw [A.top b (by omega) hle]
      exact ⟨0, .cons (hs.pop N (b::t) hN (by
        rw [Valid]; exact ⟨hb, hle, ht⟩)) (.nil _)⟩
    have hlt : a < N := by omega
    have grow : ∀ x y t, a < x → x ≤ N → 4 ≤ y → y ≤ x → Valid y t →
        ∃ k, Chain later (k+1) (cfg N (x::y::t)) (cfg N (A.op x y::t)) := by
      intro x y t hx hxN hy hxy hyT
      exact ih (N-x) (by omega) x y t hxN hy hxy hyT rfl
    obtain ⟨k, c⟩ := runCopies A (by omega) hlt grow b t (by omega) (by omega) (ht.raise (by omega))
    exact ⟨k, .cons (hs.expand N a b t hN hlt hb hle ht) c⟩

include hs in
/-- Every input after the first takes at least one macro move to fold in. -/
theorem fold {N : Nat} (A : Table N) (hN : 8 ≤ N) (a : Nat) (t : Stack)
    (ha : 4 ≤ a) (haN : a ≤ N) (ht : Valid a t) :
    4 ≤ t.foldl A.op a ∧ t.foldl A.op a ≤ N ∧
    ∃ k, t.length ≤ k ∧ Chain later k (cfg N (a::t)) (cfg N [t.foldl A.op a]) := by
  induction t generalizing a with
  | nil => exact ⟨ha, haN, 0, Nat.le_refl _, .nil _⟩
  | cons b t ih =>
    rw [Valid] at ht
    obtain ⟨hb, hle, ht⟩ := ht
    obtain ⟨i, c⟩ := hs.pair A hN a b t haN hb hle ht
    have hbound : b ≤ A.op a b ∧ A.op a b ≤ N := by
      by_cases h : a = N
      · subst a; rw [A.top b (by omega) hle]; exact ⟨Nat.le_refl _, hle⟩
      obtain ⟨hx, hxN⟩ := A.bounds a b (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, hxN⟩
    obtain ⟨hlo, hhi, j, hj, d⟩ := ih (A.op a b) (by omega) hbound.2 (ht.raise hbound.1)
    rw [List.foldl_cons, List.length_cons]
    exact ⟨hlo, hhi, (i+1)+j, by omega, c.join d⟩

include hs in
theorem eval {N : Nat} (A : Table N) (hN : 8 ≤ N) (hv : Valid N root)
    (hlen : 2 ≤ root.length) :
    4 ≤ root.foldl A.op N ∧ root.foldl A.op N ≤ N ∧
    ∃ k, 0 < k ∧ Chain later k (cfg N root) (cfg N [root.foldl A.op N]) := by
  cases root with
  | nil => simp at hlen
  | cons a t =>
    rw [Valid] at hv
    obtain ⟨ha, haN, ht⟩ := hv
    obtain ⟨hlo, hhi, k, hk, c⟩ := hs.fold A hN a t ha haN ht
    rw [List.foldl_cons, A.top a (by omega) haN]
    rw [List.length_cons] at hlen
    exact ⟨hlo, hhi, k, by omega, c⟩

private theorem width {n : Nat} (hn : 3 ≤ n) : 8 ≤ 2^n :=
  Nat.pow_le_pow_right (n := 2) (by decide) hn

include hs in
/-- Arrive at the start of width 2^n after all preceding trials fail. -/
theorem drive (T : Family) (hv : Valid 8 root) (hlen : 2 ≤ root.length)
    {n : Nat} (hn : 3 ≤ n) (miss : ∀ i, 3 ≤ i → i < n → ¬ Hit T root i) :
    ∃ k, n ≤ k+3 ∧ Chain later k (cfg 8 root) (cfg (2^n) root) := by
  induction n with
  | zero => omega
  | succ i ih =>
    by_cases hi : 3 ≤ i
    · obtain ⟨k, hk, c⟩ := ih hi (fun j hj hji => miss j hj (by omega))
      have hN := width hi
      obtain ⟨_, _, j, _, d⟩ := hs.eval (T i) hN (hv.raise hN) hlen
      have h : root.foldl (T i).op (2^i) = 2^i := by
        exact Decidable.of_not_not (miss i hi (Nat.lt_succ_self i))
      rw [h] at d
      have e := Chain.cons (hs.pop (2^i) [] hN True.intro)
        (.cons (hs.retry (2^i) hN) (.nil _))
      rw [Nat.pow_succ, Nat.mul_comm (2^i) 2]
      exact ⟨k + j + 2, by omega, (c.join d).join e⟩
    have he : i+1 = 3 := by omega
    rw [he]
    exact ⟨0, by omega, .nil _⟩

include hs in
/-- Allow three boot steps in addition to the counted macro moves. -/
theorem win (T : Family) (hv : Valid 8 root) (hlen : 2 ≤ root.length)
    {n : Nat} (hw : Wins T root n) :
    ∃ k s, n < k+3 ∧ Chain later k (cfg 8 root) s ∧ stop s := by
  obtain ⟨hn, hit, miss⟩ := hw
  obtain ⟨k, hk, c⟩ := hs.drive T hv hlen hn miss
  have hN := width hn
  obtain ⟨hlo, hhi, j, hj, d⟩ := hs.eval (T n) hN (hv.raise hN) hlen
  unfold Hit at hit
  exact ⟨k + j, _, by omega, c.join d, hs.single (2^n) _ hN hlo (by omega)⟩

include hs in
theorem misses (T : Family) (hv : Valid 8 root) (hlen : 2 ≤ root.length)
    (hn : ∀ i, 3 ≤ i → ¬ Hit T root i) (n : Nat) :
    ∃ k s, n ≤ k ∧ Chain later k (cfg 8 root) s := by
  obtain ⟨k, hk, c⟩ := hs.drive T hv hlen (n := n+3) (by omega) (fun i hi _ => hn i hi)
  exact ⟨k, _, by omega, c⟩

end Spec
end LaverStacks

#print axioms LaverStacks.Chain.join
#print axioms LaverStacks.Valid.raise
#print axioms LaverStacks.Spec.pair
#print axioms LaverStacks.Spec.fold
#print axioms LaverStacks.Spec.eval
#print axioms LaverStacks.Spec.drive
#print axioms LaverStacks.Spec.win
#print axioms LaverStacks.Spec.misses
