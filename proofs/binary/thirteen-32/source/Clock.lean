-- maxilism | CC BY 4.0
import Square33b
import SafePrices

namespace Clock
open SafeL SafeL.HotB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem capFundTwo {E : Nat} (lo : 1 ≤ E) :
    BEntry.fund E + 2 ≤ (E+1)^2 := by
  induction lo with
  | refl => decide
  | @step r _ ih =>
    rw [BEntry.fund]
    unfold BEntry.due
    simp only [Nat.pow_two, Nat.mul_succ, Nat.succ_mul] at ih ⊢
    omega

private theorem capSumEq (u : List Nat) : SafeL.Score.sum u = Safe41.Score.sum u := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [SafeL.Score.sum, Safe41.Score.sum, ih]

theorem scoreCapLarge {r E : Nat} {u : List Nat} (lo : 257 ≤ E)
    (a : SinglePath.Final r u) (width : u.length ≤ BEntry.fund E) :
    2*SafeL.Score.sum u + 2*u.length + 4 ≤ (E+1)^4 := by
  have fund := capFundTwo (E := E) (by omega)
  have room : u.length + 2 ≤ (E+1)^2 := by omega
  have dual := (Safe41.RightTime.dual u a.bound).1
  rw [capSumEq]
  calc
    _ ≤ (u.length + 2) * (u.length + 2) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
        Nat.mul_two, Nat.two_mul] at dual ⊢
      omega
    _ ≤ (E+1)^2 * (E+1)^2 := Nat.mul_le_mul room room
    _ = (E+1)^4 := (Nat.pow_add _ 2 2).symm

def Cap (T : Nat) (u : List Nat) :=
  T ≤ 2^48 + 111*SafeL.Slim.tailMass u*(SafeL.Slim.tailMass u+1)

theorem firstCap {u : List Nat} {m : Nat} (a : Transfer33b.Machine u m) :
    Cap (Transfer33b.time u m + 1) u := by
  have hi := Transfer33b.Cap.squareCap a
  unfold Cap
  rw [Nat.mul_assoc 108] at hi
  rw [Nat.mul_assoc 111]
  omega

private theorem block {k : Nat} (h : 64≤k) : 2^50*(k+1) ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : 64 ≤ k
    · have := ih hk
      rw [Nat.pow_succ]
      omega
    · have : k=63 := by omega
      subst k
      decide

theorem power {E s T d : Nat} (lo : 2^56 ≤ E) (cap : s ≤ (E+1)^4)
    (time : T ≤ 2^48 + 111*s*(s+1)) (bound : d ≤ 100000000000000) :
    (T+1)^d ≤ 2^(E-1) := by
  have h : E+1 ≤ 2^(E/2^50) :=
    Nat.le_trans (by omega : E+1 ≤ 2^50*(E/2^50+1)) (block (by omega))
  let p := E/2^50*4
  have pcap : s ≤ 2^p := by
    dsimp only [p]
    rw [Nat.pow_mul]
    exact Nat.le_trans cap (Nat.pow_le_pow_left h _)
  have pos : 1 ≤ 2^p := Nat.one_le_two_pow
  have sq : s*(s+1) ≤ 2^(p+p)*2 := by
    rw [Nat.pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul pcap (by omega)
  have one : 1 ≤ 2^(p+p) := Nat.one_le_two_pow
  have room : T+1 ≤ 2^(50+(p+p)) := by
    rw [Nat.pow_add]
    rw [Nat.mul_assoc 111] at time
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left room d)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (by dsimp only [p];omega)

#print axioms power
end Clock
