-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- On 384, all calls up through the first descent miss higher labels.
import PSpine
import Join384
set_option autoImplicit false
namespace BBZ.DOne.Port384.Spine
open Phys
open Udigit (tm tm_pow tm_two tm_zero tm_lt cs as rk as_ge as_zero as_one as_mono cs_two cs_succ)
open ColdAttack (ColdCounter rej rej_eq)
open Cold384 (Early early_miss)
variable {o K n x j d h : Nat} {T : Tab}

theorem reject_time (o s r : Nat) : rej (tm o s) r = tm o (s + r*o^s) := by
  induction r with
  | zero => simp [rej]
  | succ r ih => rw [rej,ih,tm_pow,Nat.succ_mul,Nat.add_assoc]

theorem reject_room (ho : 2 ≤ o) {s : Nat} (l : d ≤ s) : rk d ≤ tm o s := by
  have a := Nat.pow_le_pow_left ho d
  have b := Nat.lt_pow_self (n:=s) (a:=o) ho
  have c := Nat.pow_le_pow_right (show 0 < o by omega) (Nat.le_trans l (Nat.le_of_lt b))
  unfold rk tm; omega

theorem stages (ho : 2 ≤ o) : ∀ d, ColdCounter o (2*d) (tm o (cs o (d+2))) ∧
    ColdCounter o (2*d+1) (tm o (as o (d+2))) := by
  have ch : ∀ d, d+2 ≤ cs o (d+2) := by
    intro d
    have t := as_ge ho (d+1)
    have r : 0 < rk (d+1) := by rw [Udigit.rk_succ]; omega
    have g := Nat.mul_pos r (Nat.pow_pos (show 0 < o by omega) (n:=as o (d+1)))
    rw [cs_succ]; omega
  have a : ∀ d, ColdCounter o (2*d) (tm o (cs o (d+2))) := by
    intro d
    induction d with
    | zero =>
      have e : tm o (cs o 2) = (o^o)^(o^o) := by
        rw [cs_two]; change tm o (as o 1 + o^(as o 1)) = _
        rw [←tm_pow,as_one,tm,Nat.pow_one]
      rw [e]; exact .base
    | succ d ih =>
      have c := ColdCounter.step ih (reject_room ho (ch d))
      rw [reject_time] at c
      change ColdCounter o (2*d+1) (tm o (as o (d+2))) at c
      have t := ColdCounter.step c (reject_room ho (as_ge ho (d+2)))
      rw [reject_time] at t
      rw [show 2*d.succ = 2*d+1+1 by omega]
      exact t
  intro d
  have t := ColdCounter.step (a d) (reject_room ho (ch d))
  rw [reject_time] at t
  exact ⟨a d,t⟩

theorem early (ho : 2 ≤ o) (l : d < o) : Early o (tm o (cs o d)) ∧ Early o (tm o (as o d)) := by
  match d with
  | 0 => simp [Early,as_zero,cs,tm_zero]
  | 1 =>
    rw [as_one]
    exact ⟨.inl (by simp [cs,rk,tm]),.inr (.inl (by simp [tm]))⟩
  | d+2 =>
    obtain ⟨a,b⟩ := stages ho d
    exact ⟨.inr (.inr ⟨_,a,by omega⟩),.inr (.inr ⟨_,b,by omega⟩)⟩

end BBZ.DOne.Port384.Spine
