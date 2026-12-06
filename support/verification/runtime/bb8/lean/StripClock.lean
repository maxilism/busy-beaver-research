import Conclusion
import Suffix

namespace PublishedClock
open Eight BB
open Recursion (Word units ranks)
open RankSix (pairBits)

def RankOneBound := ∀ (p : W) (x : Nat) (pos : Int), ∃ n pos',
  96*x^2 ≤ n ∧ Eight.run m3 n
    (BB.encode (F (p ++ D ++ pow T 1 ++ pow D x ++ V ++ K) []) pos) =
    BB.encode (F (p ++ T ++ pow D (2*x+2) ++ V ++ K) []) pos'

def TerminalBound := ∀ (k x : Nat), 1 ≤ k → ∀ pos : Int, ∃ n pos',
  96*x^2+144*(k-1)*x ≤ n ∧ Eight.run m3 n
    (BB.encode (F (V ++ U ++ T ++ pow U 2 ++ pow T k ++ pow D x ++ V ++ K) []) pos) =
    BB.encode (doneSite x k) pos'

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

private theorem rankOneStep (h : RankOneBound) (w : Word) (m x : Nat) (pos : Int) :
    ∃ n p, 96*x^2 ≤ n ∧ Eight.run m3 n
      (BB.encode (runSite (ranks (units w (m+1)) 1) x) pos) =
      BB.encode (runSite (ranks (units w m) 1) (2*x+2)) p := by
  simpa only [siteBits, bits_ranks, unit_succ, show pow T 1 = T by rfl,
      List.append_assoc] using h (pairBits (units w m)) x pos

/-- Charge only the exact peels. The potential retained at a register x is
    32*x² - 256*x, written with additions to avoid truncated subtraction. -/
theorem timedStrip (h : RankOneBound) (w : Word) (m x : Nat) (pos : Int) :
    let z := Recursion.iter (Recursion.f 1) m x
    ∃ n p, 32*z^2+256*x ≤ n+256*z+32*x^2 ∧ Eight.run m3 n
      (BB.encode (runSite (ranks (units w m) 1) x) pos) =
      BB.encode (runSite (ranks w 1) z) p := by
  induction m generalizing x pos with
  | zero => exact ⟨0,pos, by dsimp [Recursion.iter]; omega, by simp [Recursion.iter,Eight.run]⟩
  | succ m ih =>
    obtain ⟨n,q,lower,run1⟩ := rankOneStep h w m x pos
    obtain ⟨t,p,amount,run2⟩ := ih (2*x+2) q
    simp only [Recursion.iter, Suffix.f_one]
    refine ⟨n+t,p,?_,by rw [run_add,run1,run2]⟩
    have grow : 32*(2*x+2)^2 + 256*x ≤ 96*x^2 + 256*(2*x+2) + 32*x^2 := by grind
    omega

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


/-- The certified strip and terminal segment occur in succession on one
physical trajectory from the specified source. -/
theorem from_timed_windows (raise : RankOneBound) (finish : TerminalBound)
    {initial : Eight.Cfg} {r z L : Nat} (hr : 0 < r)
    {n₁ : Nat} {p₁ : Int}
    (run₁ : Eight.run m3 n₁ initial = BB.encode
      (runSite (ranks (units (ranks Suffix.terminalBase (r-1)) L) 1) 0) p₁)
    (output : Recursion.iter (Recursion.f 1) L 0 = z) :
    ∃ n pos t f, t+f ≤ n ∧ 32*z^2 ≤ t+256*z ∧ 96*z^2+144*(r-1)*z ≤ f ∧
      Eight.run m3 n initial = BB.encode (doneSite z r) pos := by
  obtain ⟨t,p₂,lower₂,run₂⟩ := timedStrip raise (ranks Suffix.terminalBase (r-1)) L 0 p₁
  simp only [output, Nat.mul_zero, Nat.zero_pow (by decide : 0 < 2), Nat.add_zero] at lower₂
  simp only [output, Recursion.ranks_add, show r-1+1 = r by omega] at run₂
  obtain ⟨f,p₃,lower₃,run₃⟩ := finish r z hr p₂
  rw [← terminalSite] at run₃
  exact ⟨n₁+t+f,p₃,t,f,by omega,lower₂,lower₃,by rw [run_add,run_add,run₁,run₂,run₃]⟩

theorem from_macro_bounds (raise : RankOneBound) (finish : TerminalBound) :
    let r := 4*RankSix.middle 27 2
    let z := RankSix.last 27 2
    ∃ n pos t f, t+f ≤ n ∧ 32*z^2 ≤ t+256*z ∧ 96*z^2+144*(r-1)*z ≤ f ∧
      Eight.run m3 n Seed56.sourceSeed = BB.encode (doneSite z r) pos := by
  obtain ⟨L,_,reached,output⟩ := Suffix.published_strip
  obtain ⟨n₁,p₁,run₁⟩ := phasePrefix _ _ reached 227
  rw [publishedSeed] at run₁
  have pos_mul (a : Nat) (h : 0 < a) : 0 < 4*a := by omega
  exact from_timed_windows raise finish (pos_mul _ (RankSix.middle_pos 27 2)) run₁ output

end PublishedClock
