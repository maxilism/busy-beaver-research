-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import PrintedRules
import ExactSuffix

namespace PublishedClock
open Eight BB BB.PrintedClock
open Recursion (Word units ranks iter f)

def phaseClock : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, m, x => Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
      (fun _ rest n => rewriteCost k n + phaseClock k (2*n+2) 0 + rest (f (k+1) n)) m x

theorem phase_succ (k m x : Nat) : phaseClock (k+1) (m+1) x =
    rewriteCost k x + phaseClock k (2*x+2) 0 + phaseClock (k+1) m (f (k+1) x) := rfl

theorem phaseDuration (k m : Nat) (w : Word) (x : Nat) :
    Motion (phaseClock k m x) (runSite (ranks (units w m) k) x)
      (runSite (ranks w k) (iter (f k) m x)) := by
  induction k generalizing m w x with
  | zero =>
    intro pos
    refine ⟨pos,?_⟩
    simp only [phaseClock,Eight.run,Recursion.ranks_zero,Suffix.iter_zero,runSite,RankSix.bits,
      Recursion.units_add,Nat.add_comm m x]
  | succ k lower =>
    induction m generalizing w x with
    | zero =>
      intro pos
      exact ⟨pos,by simp only [phaseClock,Eight.run,Recursion.units_zero,iter]⟩
    | succ m ih =>
      have first := raiseExact (RankSix.pairBits (units w m)) k x
      have mid := lower (2*x+2) (ranks (units w m) 1) 0
      have last := ih w (f (k+1) x)
      have intermediate : ranks (ranks (units w m) 1) k = ranks (units w m) (k+1) := by
        rw [Recursion.ranks_add,Nat.add_comm 1 k]
      rw [intermediate] at mid
      change Motion _ _ (runSite (ranks (units w m) (k+1)) (f (k+1) x)) at mid
      rw [phase_succ]
      change Motion _ _ (runSite (ranks w (k+1)) (iter (f (k+1)) m (f (k+1) x)))
      have beginStep : Motion (rewriteCost k x) (runSite (ranks (units w (m+1)) (k+1)) x)
          (runSite (ranks (units (ranks (units w m) 1) (2*x+2)) k) 0) := by
        simpa only [siteBits,bits_ranks,unit_succ,show pow T 1=T by rfl,
          show RankSix.pairBits (units (ranks (units w m) 1) (2*x+2)) =
            RankSix.pairBits (ranks (units w m) 1) ++ pow D (2*x+2) from bits_units _ _,
          pow_zero,List.append_nil,List.nil_append,List.append_assoc] using first
      exact (beginStep.trans mid).trans last

private theorem feedbackSite (u x : Nat) :
    Motion (changeCost u x) (runSite (ranks Recursion.edge (u+1)) x)
      (runSite (ranks (Recursion.us (ranks Recursion.edge 1) (2*(u+1)+8)) (4*x)) 0) := by
  have bits_us (w : Word) (n : Nat) : RankSix.pairBits (Recursion.us w n) = RankSix.pairBits w ++ pow U n :=
    bits_append w false n
  simpa only [siteBits,bits_ranks,bits_us,show RankSix.pairBits Recursion.edge=V++U by rfl,
    show pow T 1=T by rfl,pow_zero,List.append_nil,List.nil_append,List.append_assoc] using feedbackExact u x

def earlyClock (j p : Nat) :=
  let x := RankSix.first j p
  let y := RankSix.middle j p
  phaseClock (RankSix.rank j) p 0 + changeCost (RankSix.rank j-1) x +
    phaseClock (4*x) (j+3) 0 + changeCost (4*x) y

theorem earlyDuration (j p : Nat) :
    let x := RankSix.first j p
    let r := 4*RankSix.middle j p
    Motion (earlyClock j p) (site (Suffix.seed j p))
      (runSite (ranks (units Suffix.terminalBase (2*x+2)) r) 0) := by
  let x := RankSix.first j p
  let y := RankSix.middle j p
  have first := phaseDuration (RankSix.rank j) p Recursion.edge 0
  change Motion _ (site (Suffix.seed j p)) (runSite (ranks Recursion.edge (RankSix.rank j)) x) at first
  have f1 := feedbackSite (RankSix.rank j-1) x
  rw [show RankSix.rank j-1+1=RankSix.rank j by unfold RankSix.rank; omega,
    show 2*RankSix.rank j+8=4*(j+3) by unfold RankSix.rank; omega] at f1
  have second := phaseDuration (4*x) (j+3) (ranks Recursion.edge 1) 0
  rw [Recursion.ranks_add,Nat.add_comm 1 (4*x)] at second
  change Motion _ _ (runSite (ranks Recursion.edge (4*x+1)) y) at second
  have f2 := feedbackSite (4*x) y
  have path := ((first.trans f1).trans second).trans f2
  change Motion (earlyClock j p) (site (Suffix.seed j p)) (runSite (ranks (units Suffix.terminalBase (2*x+2)) (4*y)) 0)
  simpa only [earlyClock,x,y,Suffix.terminalBase,units,Recursion.us_add,show 2+4*(2*RankSix.first j p+2)=2*(4*RankSix.first j p+1)+8 by omega]
    using path

def totalClock (j p : Nat) :=
  let x := RankSix.first j p
  let r := 4*RankSix.middle j p
  let z := RankSix.last j p
  35243+ (earlyClock j p + phaseClock r (2*x+2) 0) +
    (96*z^2+208*(r-1)*z+672*z+140*(r-1)+511) + 1

private theorem complete (j p : Nat) (pos : Int) (start : Nat)
    (atSeed : RankClock.cfg Record.standard start = Record.relabel (BB.encode (site (Suffix.seed j p)) pos)) :
    let r := 4*RankSix.middle j p
    let z := RankSix.last j p
    RankClock.FirstHalt Record.standard
      (start+(earlyClock j p+phaseClock r (2*RankSix.first j p+2) 0)+
      (96*z^2+208*(r-1)*z+672*z+140*(r-1)+511)+1) := by
  let r := 4*RankSix.middle j p
  let z := RankSix.last j p
  have hr : 0<r := by dsimp [r]; have h := RankSix.middle_pos j p; omega
  have full := (earlyDuration j p).trans (phaseDuration r (2*RankSix.first j p+2) Suffix.terminalBase 0)
  obtain ⟨q,h⟩ := full pos
  obtain ⟨v,endp⟩ := terminalPreExact (r-1) z q
  rw [show r-1+1=r by omega,← terminalSite] at endp
  apply RankClock.first_of_A1 (c:=Record.relabel (BB.encode (doneSite z r) v)) _ rfl rfl
  change Eight.run Record.standard ((start+_)+_) blank = _
  change run Record.standard start blank = _ at atSeed
  rw [run_add _ (start+_) _,run_add _ start _,atSeed,Record.swap_run,h]
  exact endp

private theorem withSeed (j p : Nat) (pos : Int)
    (seed : RankClock.cfg Record.standard 35243 = Record.relabel (BB.encode (site (Suffix.seed j p)) pos)) :
    RankClock.FirstHalt Record.standard (totalClock j p) := complete j p pos 35243 seed

set_option maxRecDepth 4096 in
/-- A closed recursive expression for every physical move from the blank tape
    to first entry into Z on the published table. -/
theorem exact_blank_clock : RankClock.FirstHalt Record.standard (totalClock 27 2) := by
  have h0 : RankClock.cfg Record.standard 35243 = Record.relabel Seed56.sourceSeed :=
    Seed56.checked.trans (show Seed56.exactSeed = Record.relabel Seed56.sourceSeed from rfl)
  have atSeed : RankClock.cfg Record.standard 35243 = Record.relabel (BB.encode (site (Suffix.seed 27 2)) 227) := by
    exact h0.trans (congrArg Record.relabel publishedSeed.symm)
  exact withSeed 27 2 227 atSeed

#print axioms exact_blank_clock
end PublishedClock
