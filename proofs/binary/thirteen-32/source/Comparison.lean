-- maxilism | CC BY 4.0
import ThirteenJoin
import Tables
import OddPrice
import Clock
import B33Price

namespace Thirteen
open SafeL SafeL.HotB Deep.Seed
open SafeL.HotB.Transfer33b (Board blankBoard OnesAt physicalLong)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem gap :
    ∃ u m v n, Result u m ∧ Transfer33b.Machine v n ∧
      let T := Transfer33b.time v n + 1
      let S := 3*u.length+16
      (∀ d : Nat, d ≤ 100000000000000 → (T+1)^d < S) ∧ S ≤ time u m := by
  obtain ⟨u,m,A⟩ := complete
  obtain ⟨e,i,dr,more⟩ := A.path.size
  obtain ⟨v,n,B⟩ := Transfer33b.halt33b
  obtain ⟨f,j,r,_,reserve⟩ := B33Price.trace B.source
  have step := OddPrice.next (h:=10) (by decide) (by decide) r dr
  have lo := OddPrice.tall r
  have width : v.length ≤ BEntry.fund f.length := by
    simpa only [Nat.zero_add] using reserve.width
  have cap := Clock.scoreCapLarge (E:=f.length) (by omega) B.source width
  refine ⟨u,m,v,n,A,B,?_,A.bound⟩
  intro d hd
  have pow := Clock.power lo cap (Clock.firstCap B) hd
  rw [show f.length-1 = f.length-2+1 by omega,Nat.pow_succ] at pow
  omega

private theorem transferWalk {t : Nat} {a b : Board} (h : Transfer33b.LongWalk t a b) :
    Walk physicalLong t a b := by
  induction h with
  | refl => exact .refl _
  | cons step _ ih => exact .cons step ih

def Halts (table : Table) (z t s : Nat) : Prop :=
  ∃ b, Walk table t blankBoard b ∧ b.q = z ∧ next table b = none ∧ OnesAt b s ∧
    ∀ n c, Walk table n blankBoard c → next table c = none → n = t ∧ c = b

theorem comparison :
    ∃ t s T S, Halts physical 32 t s ∧ Halts physicalLong 33 T S ∧
      S ≤ T ∧ T < s ∧ (∀ d : Nat, d ≤ 100000000000000 → (T+1)^d < s) ∧ s ≤ t := by
  obtain ⟨u,m,v,n,h,k,p,q⟩ := gap
  have w := transferWalk k.pair.long
  have stop : next physicalLong (Transfer33b.lastLong (Score.expected v)) = none := k.pair.longHalt
  have lower := p 1 (by decide)
  rw [Nat.pow_one] at lower
  refine ⟨time u m,3*u.length+16,Transfer33b.time v n+1,SafeL.Slim.tailMass v+1,
    h.actual,⟨_,w,rfl,stop,k.long,fun _ _ a b => a.unique w b stop⟩,?_,by omega,p,q⟩
  exact scoreBound w k.long

#print axioms comparison
end Thirteen
