-- maxilism | CC BY 4.0 for original contributions
import SLocal
import STrigger
import SEnv
import SReady
import EIdle

/- Instantiate the single-template interface. Arbitrary formulas,
   parameters of all permitted sorts, no inhabitedness premise. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Guard
variable {t : Lev} {K H W M P : Nat}

private theorem linearSpace {s : Nat} (w : 100000*s^2 ≤ W) (h : 100 ≤ s) : 100000*s ≤ W := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) w
  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)

private theorem soundSpace {n s d b : Nat} (w : 100000*s^2 ≤ W) (h : 100 ≤ s)
    (x : d ≤ 200*s) (y : n ≤ s) (z : b ≤ 30*s) : d+n*(500*b+10000) ≤ W := by
  have e : 500*b+10000 ≤ 16000*s := by omega
  have f := Nat.mul_le_mul y e
  rw [Nat.mul_left_comm,Nat.mul_comm s s,← Nat.pow_two] at f
  have l : s ≤ s^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem triggerSpace (R : Rule (cell t)) (l : 3000 ≤ W) :
    3000*(W+scale R) ≤ (W+scale R)^2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)

private theorem leafBudget (a : Template K H) (u : Le (pwr a.el) t) (k : typeSlot t = K+3) :
    budget (leaf u a.body) ≤ 30*(K+H+100) := by
  have r := a.room; have s := a.size; have n := a.length
  rw [high] at r; rw [budget,leafSize]; omega

theorem concrete (a : Template K H) (w : 100000*(K+H+100)^2 ≤ W) :
    ∃ A : Act (atLevel K), Handles A a W := by
  let t := atLevel K
  have k : typeSlot t = K+3 := slotLevel K
  have r := a.room; rw [high] at r
  have s := a.size; have n := a.length
  have x : typeSlot (pwr a.el) ≤ typeSlot t := by omega
  let u := toLevel _ _ x
  let F := leaf u a.body
  have v : budget F ≤ 30*(K+H+100) := leafBudget a u k
  have l := linearSpace w (by omega)
  refine ⟨close (loop F),?_,?_,?_⟩
  · exact Nat.le_trans (loopSize F) (by omega)
  · intro M P m
    have p := loopLocal (K:=K) (M:=M) (P:=P) F (leafSound u a.body (by omega)) (by omega)
    exact p.up (soundSpace w (by omega) (by omega) (by omega) v)
  · intro M P R m Δ e j d b
    have y : 3000*(W+scale R) ≤ (W+scale R)^2 := triggerSpace R (by omega)
    have y' := Nat.le_trans y m
    have a' : permits (whole .z) (thenR (wk (pwr a.el)) (wk (book (cell t)))) Δ M P := permitsEnv (P:=P) (M:=M) (a:=a) (by omega) e j
    have b' := fromExact (P:=P) (M:=M) a u (by omega) e j b
    have hi : high (book (cell t)::pwr a.el::a.ctx) ≤ K+8 := by
      rw [high]; have := a.room
      simp only [typeSlot]; omega
    have len : (book (cell t)::pwr a.el::a.ctx).length ≤ H+2 := by
      simp only [List.length_cons]; omega
    refine (loopTrigger F (thenR (wk (pwr a.el)) (wk (book (cell t))))
      (by omega) (by omega) j d a' b').mono ?_
    refine Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨?_,?_⟩) _) (show 2000*(W+scale R)+5*a.ctx.length ≤ _ by omega)
    · omega
    · omega

#print axioms concrete
end FiniteTypes.Birth
