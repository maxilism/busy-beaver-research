-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Conclusion
import ClockSuffix

namespace PublishedClock
open Eight BB
open Recursion (Word units ranks)
open RankSix (pairBits)

theorem bits_append (w : Word) (b : Bool) (n : Nat) :
    pairBits (w ++ List.replicate n b) = pairBits w ++ pow [b,true] n := by
  rw [RankSix.pairBits, List.flatMap_append]
  apply congrArg (fun t => pairBits w ++ t)
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.flatMap_append, ih, pow_succ]; rfl

theorem bits_units (w : Word) (n : Nat) :
    pairBits (units w n) = pairBits w ++ pow D n := by
  rw [Recursion.units, Recursion.us, bits_append, pow_D]
  rfl

theorem bits_ranks (w : Word) (r : Nat) :
    pairBits (ranks w r) = pairBits w ++ pow T r := by
  rw [Recursion.ranks, Recursion.vs, bits_append, pow_T]
  rfl

theorem siteBits (w : Word) (x : Nat) :
    runSite w x = F (pairBits w ++ pow D x ++ V ++ K) [] := by
  unfold runSite RankSix.bits
  rw [bits_units]
  rfl

theorem unit_succ (w : Word) (m : Nat) :
    pairBits (units w (m+1)) = pairBits (units w m) ++ D := by
  rw [bits_units, bits_units, pow_succ, List.append_assoc]

theorem phasePrefix (entry stop : Recursion.Cfg) (path : Recursion.Reach entry stop)
    (pos : Int) : ∃ n p, Eight.run m3 n (BB.encode (site entry) pos) = BB.encode (site stop) p := by
  have hp := peel reflect
  have ha := preparation reflect turn shift skip
  have hf := finishPrep spill reflect closeWin shift
  exact realize (interpret (raiseWin hp ha hf) (feedback hp ha hf resetWin shift)
    (haltWin hp ha spill reflect turn shift) path) pos

theorem terminalSite (k x : Nat) :
    runSite (ranks Suffix.terminalBase k) x =
    F (V ++ U ++ T ++ pow U 2 ++ pow T k ++ pow D x ++ V ++ K) [] := by
  rw [siteBits,bits_ranks]
  have base : pairBits Suffix.terminalBase = V++U++T++pow U 2 := rfl
  rw [base]

set_option maxRecDepth 4096 in
theorem publishedSeed :
    BB.encode (site (Suffix.seed 27 2)) 227 = Seed56.sourceSeed := by decide

end PublishedClock
