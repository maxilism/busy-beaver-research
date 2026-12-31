-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- Auxiliary ladder. Its first positive label is not a round result.
import Band
set_option autoImplicit false
namespace BBZ.DOne.Port384.Auxiliary
open Phys
open Udigit (tm tm_lt tm_two tm_zero)

structure Built (L : Ladder) (o K : Nat) : Prop where
  zero : hl L o 0 = 1
  one : hl L o 1 = tm o 2
  run : ∀ k, 2 ≤ k → k < K → @RunG L o k [] o (hl L o k)

section
variable [L : Ladder] {o K k h n m y : Nat} {T : Tab}

theorem Built.below (b : Built L o K) (l : k ≤ K) : Built L o k :=
  ⟨b.zero,b.one,fun j p u => b.run j p (by omega)⟩

theorem Built.time (b : Built L o K) (j : Nat) (p : 0 < j) (l : j < K) : Time o (pl o j) := by
  by_cases e : j = 1
  · subst j; exact ⟨2,b.one⟩
  obtain ⟨s,_,r⟩ := run_later (b.run j (by omega) l) ⟨0,Udigit.From.refl _,tm_zero.symm⟩
  exact ⟨s,r⟩

theorem Built.good (b : Built L o K) (ord : Order o K) : Good o K := by
  refine ⟨?_,fun a c => ord _ _ a c⟩
  intro j u
  by_cases e : j = 0
  · subst j;exact ⟨0,b.zero.trans (Nat.pow_zero o).symm⟩
  obtain ⟨s,v⟩ := b.time j (by omega) u
  exact ⟨_,v⟩

theorem Built.cert (ho : 2 ≤ o) (ko : K ≤ o) (b : Built L o K) (p : 2 ≤ k) (l : k < K)
    (ord : Order o k) (c : Clears o k) : RunC o k [] o (pl o k) := by
  have r : RunG o k [] o (pl o k) := b.run k p l
  exact certify ho (by omega) ((b.below (by omega)).good ord) r [] (by rw [lt]) (Nat.le_refl _)
    (fun _ => Inv.empty ho) ho ⟨1,(Nat.pow_one o).symm⟩ c

/-- The height-one bound is used for nonempty restored tables only. -/
def Paid (o K : Nat) : Prop := ∀ k T n y, 0 < k → k < K → o ≤ n → T ≠ [] →
    RunG o k T n y → pl o k ≤ y

theorem first_paid (ho : 2 ≤ o) (hn : o ≤ n) (ne : T ≠ []) (r : RunG o 1 T n y) :
    tm o 2 ≤ y := by
  cases r with
  | next s r =>
    cases r
    have a := sweep_big ho (by omega) ne s
    have d := Nat.le_trans (Nat.pow_le_pow_left hn o) (Nat.pow_le_pow_right (by omega : 0 < n) hn)
    have e : tm o 2 = (o^o)^o := by rw [tm,Nat.pow_two,Nat.pow_mul]
    rw [e]
    exact Nat.pow_le_pow_left (Nat.le_trans d a) o

theorem Built.paid (ho : 2 ≤ o) (ko : K ≤ o) (b : Built L o K)
    (ord : Order o K) (c : ∀ k, 2 ≤ k → k < K → Clears o k) : Paid o K := by
  intro k T n y p l hn ne r
  by_cases e : k = 1
  · subst k
    rw [show pl o 1 = tm o 2 from b.one]
    exact first_paid ho hn ne r
  have small : Order o k := fun i j a u => ord i j a (by omega)
  have cr := b.cert ho ko (by omega) l small (c k (by omega) l)
  have w := compare (ρ:=fun _ x => x) ho (Nat.le_refl 1) cr (fun _ => rfl) .nil ho
    (by rw [Nat.one_mul];exact hn) r
  simpa using w.1

theorem Built.order (ho : 2 ≤ o) (ko : K ≤ o) (b : Built L o K)
    (c : ∀ k, 2 ≤ k → k < K → Clears o k) : Order o K := by
  induction K with
  | zero => intro i j _ l; omega
  | succ K ih =>
    have a : Order o K := ih (by omega) (b.below (by omega)) (fun k p l => c k p (by omega))
    intro i j ij jK
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jK) with l|rfl
    · exact a i j ij l
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    have last : pl o k < pl o (k+1) := by
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl|rfl|p
      · rw [show pl o 0 = 1 from b.zero,show pl o 1 = tm o 2 from b.one]
        exact tm_two ho _
      · have q : pl o 2 = tm o 3 := ColdAttack.label_two ho (b.run 2 (by decide) (by omega))
        rw [show pl o 1 = tm o 2 from b.one,q];exact tm_lt ho (by decide)
      · have small : Order o k := fun i j p q => a i j p (by omega)
        have g : o * pl o k ≤ pl o (k+1) :=
          gap ho (by omega) (b.cert ho ko p (by omega) small (c k p (by omega))) (b.run _ (by omega) (by omega))
        have z : 0 < pl o k := Ladder.pos ho
        have := Nat.mul_le_mul_right (pl o k) ho
        omega
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ij) with q|rfl
    · exact Nat.lt_trans (a i k q (by omega)) last
    · exact last
end
end BBZ.DOne.Port384.Auxiliary
