-- maxilism | CC BY 4.0 for original contributions
import BProgress
import BPullLine
import BPullWO

/- Recover the complete ordered-frame obligation of the proof
   translation from the local generator interface. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
open Ordered.High (order wo anti good)
variable {g h : Ctx} {j t : Lev} {R N : Rule (cell t)} {M P d K H : Nat} {Γ : Hyps g}
variable {B : V g (book (cell t))} {L : List (Guard.Template K H)}

private theorem goodUp (S : Form [j]) (T : Form [j,j]) (ρ : Ren g h) :
    (good S T).ren ρ = good S T := by
  have e : (order T).ren (lift j (lift j ρ)) = order T := High.orderRen T ρ
  simp only [good,Form.ren,High.inhabitedRen,transRen,High.antiRen,e,High.woRen]

theorem orderAt (w : scale R + 500 ≤ M) (u : Le j t) (j₀ : joined R B ∈ Γ)
    (v : valid R B ∈ Γ) (a : RPrv M P d Γ (High.inhabited (domain R u))) :
    RPrv M P (d+100*scale R+6010) Γ (good (domain R u) (compareOn R u)) := by
  have w' : cost R+500 ≤ M := by unfold scale at w; omega
  have b : cost R ≤ scale R := by unfold scale; omega
  refine .andI (a.mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (joinOrderSize _) (by omega))
    ((joinOrder w' j₀ v).mono (by omega)) (.andE (.head _) (.andE (.tail _ (.head _)) ?_))
  have h := High.goodSize (g:=g) (domain R u) (compareOn R u)
  have e := pullSize R u
  simp only [good,sz] at h
  refine RPrv.have' _ (by rw [sz]; omega)
    ((pullLine u w (.tail _ (.tail _ (.head _))) (.head _)).mono (by omega)) ?_
  refine .andE (.head _) (.andI (.hyp (.head _)) (.andI (.hyp (.tail _ (.head _))) ?_))
  exact (pullWO u w (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).mono (by omega)

/-- The arbitrary surrounding context does not enter this cost. -/
theorem orderLaw (f : Laws R N M P d) (w : weight R N+500 ≤ M) (s : Seeded R N K M P d)
    {i : Lev} (u : Le (pwr i) t) (b : typeSlot (pwr i) ≤ K) :
    RPrv M P (measure R N d) Γ (good (domain R u) (compareOn R u)) := by
  refine RPrv.mono (withSolution f w (e:=d+100*scale R+6010) ?_)
    (by unfold measure weight scale; omega)
  intro Δ _ j v c
  rw [Form.up,goodUp]
  exact orderAt (by unfold weight at w; omega) u j v (s u b j v c)

def width (R N : Rule (cell t)) (K : Nat) := weight R N + 8*K+200

namespace Generator

theorem frame (q : Generator R N K H M P d L) :
    Guard.OrderedFrame (guards R) K H (width R N K) M P (measure R N d) := by
  have f := q.space
  have b : scale R ≤ weight R N := Nat.le_max_left _ _
  have w : weight R N+500 ≤ M := by omega
  constructor
  · constructor
    · intro i; have := guardsSize R i; omega
    · intro g i z
      let u := toLevel (pwr i) t (Nat.le_trans (Nat.le_of_lt z) q.big)
      unfold Guard.ok
      rw [guardsAt R u]
      exact inhabit q.laws w q.seed u (Nat.le_of_lt z)
    · intro g k X Y l
      exact (downward q.safe (by omega) q.big X Y l).mono (by unfold measure; omega)
  · intro g _ _ i z
    let u := toLevel (pwr i) t (Nat.le_trans z q.big)
    rw [guardsAt R u]
    exact ⟨compareOn R u,Nat.le_trans (pullSize R u) (by unfold width; omega),orderLaw q.laws w q.seed u z⟩
  · intro i; have := guardsSize R i; unfold width; omega
  · unfold width; omega

theorem admits (q : Generator R N K H M P d L) :
    ∀ a ∈ L, Guard.Admits (guards R) M P (measure R N d) a :=
  fun a m => admitFromProgress q.laws (by have := q.space; omega) a (q.progresses a m)

end Generator
#print axioms orderLaw
#print axioms Generator.frame
#print axioms Generator.admits
end FiniteTypes.Birth
