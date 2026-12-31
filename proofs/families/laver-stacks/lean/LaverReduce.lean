-- maxilism | CC BY 4.0 for original contributions
import LaverVal
import LaverRaw
import LaverProj

/- Iteration of the projection for the finite Laver tables used in
   hzyhhzy's machine family. -/
namespace LaverStacks

theorem clip_down {k n a : Nat} (h : k ≤ n) : clip k (down (2^n) a) = clip k a := by
  unfold down
  split
  · rfl
  next gt =>
    have d := Nat.pow_dvd_pow 2 h
    have he : (a - 2^n) % 2^k = a % 2^k := by
      rw [← Nat.mod_mod_of_dvd a d, Nat.mod_eq_sub_mod (Nat.le_of_not_ge gt),
        Nat.mod_mod_of_dvd _ d]
    exact congrArg (fun x => if x = 0 then 2^k else x) he

theorem downClip {n a : Nat} (ha : 1 ≤ a) (hA : a ≤ 2^(n+1)) :
    down (2^n) a = clip n a := by
  rw [Nat.pow_succ] at hA
  have h : InRow n (down (2^n) a) := by
    unfold InRow down
    split <;> constructor <;> omega
  exact (clip_id h.1 h.2).symm.trans (clip_down (Nat.le_refl n))

theorem reduce (T : Family)
    {n k a b : Nat} (h : k ≤ n)
    (ha : 1 ≤ a) (hA : a ≤ 2^n) (hb : 1 ≤ b) (hB : b ≤ 2^n) :
    clip k ((T n).op a b) = (T k).op (clip k a) (clip k b) := by
  induction h generalizing a b with
  | refl =>
    have h := inOp T (n := k) (a := a) (b := b) ⟨ha, hA⟩ ⟨hb, hB⟩
    rw [clip_id h.1 h.2, clip_id ha hA, clip_id hb hB]
  | @step n h ih =>
    rw [← clip_down (a := (T (n+1)).op a b) h, proj T n a b ha hA hb hB,
      downClip ha hA, downClip hb hB,
      ih (clip_pos n a) (clip_le n a) (clip_pos n b) (clip_le n b),
      clip_clip h, clip_clip h]

end LaverStacks

#print axioms LaverStacks.clip_down
#print axioms LaverStacks.downClip
#print axioms LaverStacks.reduce
