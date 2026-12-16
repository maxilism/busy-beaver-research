import FullClock
import Rank56FirstClock

namespace PublishedClock
open Recursion (iter f)
open BB.PrintedClock

def potential (v n : Nat) := 32*n^2+(368+208*v)*n

private theorem charge (v k pad x : Nat) (h : k ≤ v) :
    rewriteCost k x + potential v (pad+(x+1)) ≤ potential v (pad+(2*x+2)) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : rewriteCost k x + potential (k+b) (pad+(x+1)) +
      64*pad*(x+1)+208*b*(x+1)+24*(k+1) = potential (k+b) (pad+(2*x+2)) := by
    unfold rewriteCost potential
    grind
  omega

theorem amortized (v k m x pad : Nat) (hv : k ≤ v) :
    phaseClock k m x + potential v (pad+m+x) ≤ potential v (pad+iter (f k) m x) := by
  induction k generalizing m pad x with
  | zero => simp only [phaseClock,Suffix.iter_zero,Nat.zero_add]; rw [Nat.add_comm x m,Nat.add_assoc]; exact Nat.le_refl _
  | succ k lower =>
    induction m generalizing pad x with
    | zero => change 0 + potential v (pad+0+x) ≤ potential v (pad+x); simp
    | succ m ih =>
      have a := charge v k (pad+m) x (by omega)
      have b := lower (2*x+2) 0 (pad+m) (by omega)
      have c := ih (f (k+1) x) pad
      change phaseClock k (2*x+2) 0 + potential v (pad+m+(2*x+2)+0) ≤
        potential v (pad+m+f (k+1) x) at b
      simp only [Nat.add_zero] at b
      rw [phase_succ,iter,show pad+(m+1)+x=pad+m+(x+1) by omega]
      omega

private theorem phaseUpper (k m : Nat) :
    phaseClock k m 0 ≤ potential k (iter (f k) m 0) := by
  have h := amortized k k m 0 0 (Nat.le_refl _)
  simp only [Nat.zero_add,Nat.add_zero] at h
  omega

private theorem monoPot {k x r : Nat} (hk : k ≤ r) (hx : x ≤ r) :
    potential k x ≤ potential r r := by
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
    (Nat.mul_le_mul (by omega) hx)

private theorem monoChange {k x r : Nat} (hk : k ≤ r) (hx : x ≤ r) :
    changeCost k x ≤ changeCost r r := by
  unfold changeCost
  have h1 := Nat.pow_le_pow_left hx 2
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 416 hk) hx
  omega

private theorem middleLarge (j x : Nat) : 4*x ≤ iter (f (4*x)) (j+3) 0 := by
  have h := ClockArithmetic.level_gain (4*x) 0
  have grows (m y : Nat) : y ≤ iter (f (4*x)) m y := by
    induction m generalizing y with
    | zero => exact Nat.le_refl _
    | succ m ih => rw [iter]; have a := ih (f (4*x) y); have b := ClockArithmetic.level_gain (4*x) y; omega
  have h' := grows (j+2) (f (4*x) 0)
  change 4*x ≤ iter (f (4*x)) (j+2) (f (4*x) 0)
  omega

def upperClock (r z : Nat) :=
  128*z^2 + (416*r+1040)*z + 1504*r^2+4404*r+37621

private theorem combineUpper {r z n₁ n₂ n₃ early middle term : Nat}
    (h1 : n₁ ≤ potential r r) (h2 : n₂ ≤ potential r r)
    (h3 : n₃ ≤ potential r z) (ha : early ≤ changeCost r r)
    (hb : middle ≤ changeCost r r)
    (hc : term = 96*z^2+208*(r-1)*z+672*z+140*(r-1)+511) :
    35243+(n₁+early+n₂+middle+n₃)+term+1 ≤ upperClock r z := by
  have low := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 208 (Nat.sub_le r 1))
  have idn : 35243+(potential r r+changeCost r r+potential r r+changeCost r r+potential r z)+
      (96*z^2+208*r*z+672*z+140*r+511)+1 = upperClock r z := by
    unfold potential changeCost upperClock
    grind
  omega

private theorem lastPhaseUpper (j p : Nat) :
    let r := 4*RankSix.middle j p
    phaseClock r (2*RankSix.first j p+2) 0 ≤ potential r (RankSix.last j p) := phaseUpper _ _

private theorem generalUpper (j a : Nat) (hk : RankSix.rank j ≤ 4*RankSix.middle j a) :
    totalClock j a ≤ upperClock (4*RankSix.middle j a) (RankSix.last j a) := by
  let x := RankSix.first j a
  let y := RankSix.middle j a
  let r := 4*y
  let z := RankSix.last j a
  have m := middleLarge j x
  change 4*x ≤ y at m
  have p := phaseUpper (RankSix.rank j) a
  have q := phaseUpper (4*x) (j+3)
  have s := lastPhaseUpper j a
  change phaseClock (RankSix.rank j) a 0 ≤ potential (RankSix.rank j) x at p
  change phaseClock (4*x) (j+3) 0 ≤ potential (4*x) y at q
  change RankSix.rank j ≤ r at hk
  have hy : y ≤ r := by dsimp only [r]; omega
  have hx : x ≤ r := by omega
  have hq : 4*x ≤ r := by omega
  exact combineUpper (r:=r) (z:=z) (Nat.le_trans p (monoPot hk hx)) (Nat.le_trans q (monoPot hq hy)) s
    (monoChange (Nat.le_trans (Nat.sub_le _ _) hk) hx) (monoChange hq hy) rfl

theorem total_upper :
    totalClock 27 2 ≤ upperClock (4*RankSix.middle 27 2) (RankSix.last 27 2) :=
  generalUpper 27 2 (Nat.le_trans (by decide : RankSix.rank 27 ≤ 120) ClockArithmetic.publishedRanks.1)

theorem quadratic_bracket :
    ∃ T, M8Span.FirstHalt Record.standard T ∧ (RankSix.score 27 2)^2 < 2*T ∧
      T ≤ upperClock (4*RankSix.middle 27 2) (RankSix.last 27 2) := by
  obtain ⟨T,h,_,_,lower⟩ := rank56_first_clock
  exact ⟨T,h,lower,RankClock.unique_first h exact_blank_clock ▸ total_upper⟩

#print axioms quadratic_bracket
end PublishedClock
