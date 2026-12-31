-- maxilism | CC BY 4.0 for original contributions
import TenMachine

/- Symbolic transition prefix for a nonempty stack. Only the blank-tape
   initialization and finite table checks use explicit evaluation. -/
namespace Ten
open TM LaverStacks

theorem size : Size M 10 3 := by decide +kernel

theorem halt_table : ∀ q : Fin 10, ∀ x : Fin 3,
    (M q x).2.2 = Z ↔ (q.val = B ∧ x.val = 0) := by decide +kernel

theorem halt_entry : M B 0 = (1, true, Z) := rfl

private theorem sweep1 (q : Nat)
    (s : ∀ ls rs, Later M (r q ls (1 :: rs)) (r q (ls ++ [2]) rs))
    (n : Nat) (ls rs : W) :
    Star M (r q ls (ones n ++ rs)) (r q (ls ++ twos n) rs) := by
  induction n generalizing ls with
  | zero => simpa [ones,twos] using Star.refl M (r q ls rs)
  | succ n ih =>
    simpa [ones,twos,List.replicate_succ] using
      ((s ls (ones n ++ rs)).star (ih (ls ++ [2]))).weaken (j := 0) (by decide)

private theorem first (p : Nat) (hp : 1 ≤ p) (u : W) :
    Later M (r E [] (ones p ++ 2 :: u)) (r B (twos p ++ [1]) u) := by
  obtain _|p := p
  · contradiction
  have h := (stepE1 [] (ones p ++ 2 :: u)).star (sweep1 H stepH1 p [2] (2 :: u))
  simpa [ones,twos,List.replicate_succ] using h.trans (stepH2 ([2] ++ twos p) u)

private theorem second (p d : Nat) (u : W) :
    Later M (r B (twos p ++ [1]) (ones d ++ 2 :: u))
      (l A (twos p ++ [1] ++ twos d) (0 :: u)) :=
  (sweep1 B stepB1 d (twos p ++ [1]) (2 :: u)).later (stepB2 _ _)

theorem pop (N : Nat) (t : Stack) : Later M (cfg N (N :: t)) (cfg N t) := by
  simp only [cfg,word,Nat.sub_self]
  exact stepE2 [] (word N t)

theorem single (N a : Nat) (ha : a < N) : Stop M (cfg N [a]) := by
  have h := first (N-a) (by omega) (ones (a-2))
  have s := sweep1 B stepB1 (a-2) (twos (N-a) ++ [1]) []
  rw [List.append_nil] at s
  exact (h.star s).stop ((stepB0r _).stop (Stop.halt M rfl))

theorem expandPrefix (N a b : Nat) (t : Stack) (ha : a < N) :
    Later M (cfg N (a :: b :: t))
      (l A (twos (N-a) ++ [1] ++ twos (a-b)) (0 :: word b t)) :=
  (first (N-a) (by omega) (ones (a-b) ++ 2 :: word b t)).trans
    (second (N-a) (a-b) (word b t))

theorem boot_run : run M 141 blank = some (cfg 8 ten) := by decide +kernel

theorem boot_exact : Runs M 141 blank (cfg 8 ten) := run_runs boot_run

theorem boot : Many M 3 blank (cfg 8 ten) := (run_many boot_run).weaken (by decide)

end Ten

#print axioms Ten.size
#print axioms Ten.halt_table
#print axioms Ten.halt_entry
#print axioms Ten.pop
#print axioms Ten.single
#print axioms Ten.expandPrefix
#print axioms Ten.boot_run
#print axioms Ten.boot_exact
#print axioms Ten.boot
