-- maxilism | CC BY 4.0 for original contributions
import GData

/-! An ambient output with exact support gives the guarded comprehension.
    At positive input types, the defining equivalence with `ok ∧ body`
    is weakened to the equivalence with `body` on guarded points. No cut
    or extra bound on the body is needed. Calculus: hzyhhzy, Free Return. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free Ordered.High
variable {g h : Ctx} {k : Lev} {A : Domain} {M P : Nat} {Γ : Hyps g}

/-- Exact support on the input carrier. Numbers need no guard. -/
def supported (A : Domain) {k : Lev} {g : Ctx} (a : Form (k::g)) : Form (k::g) :=
  wrap A k (rel A a)

theorem supportedRen (A : Domain) (a : Form (k::g)) (ρ : Ren g h) :
    (supported A a).ren (lift k ρ) = supported A (a.ren (lift k ρ)) := by
  unfold supported
  rw [wrapRen,relRen]

/-- A guarded counterexample contradicts the exact equivalence instantiated
    at its own witness. -/
private theorem stripSupport {F C B : Form (k::g)}
    (m : Form.all k (F.iffF (C.conj B)) ∈ Γ) :
    RPrv M P 12 Γ (.neg (.ex k (C.conj (F.iffF B).neg))) := by
  refine .negI (.exE (.head _) (.andE (.head _) (.negE (.tail _ (.head _)) ?_)))
  refine .allE (a:=(F.iffF (C.conj B)).ren (keepArg k k))
    (.tail _ (.tail _ (.tail _ (more_mem k (.tail _ m))))) .z ?_
  rw [again]
  refine .iffI ?_ ?_
  · refine .andE (.tail _ (.head _)) (.impE (.head _) (.hyp (.tail _ (.tail _ (.head _)))) ?_)
    exact .andE (.head _) (.hyp (.tail _ (.head _)))
  · exact .iff2 (.tail _ (.head _)) (.andI (.hyp (.tail _ (.tail _ (.head _)))) (.hyp (.head _)))

/-- Exactness implies the guarded defining formula for an arbitrary set. -/
theorem supportedIsSet (Y : V g (pwr k)) (a : Form (k::g))
    (m : IsSet Y (supported A a) ∈ Γ) : RPrv M P 12 Γ (rel A (IsSet Y a)) := by
  cases k with
  | n => exact .hyp m
  | pwr i => exact stripSupport m

theorem supportedDef {Δ : Hyps (pwr k::g)} (a : Form (k::g))
    (m : setDef (supported A a) ∈ Δ) : RPrv M P 12 Δ (rel A (setDef a)) := by
  change IsSet .z ((supported A a).ren (lift k (wk (pwr k)))) ∈ Δ at m
  rw [supportedRen] at m
  exact supportedIsSet .z (a.ren (lift k (wk (pwr k)))) m

/-- The given set itself is a guarded witness. -/
theorem exactGuardSmall {Δ : Hyps (pwr k::g)} (a : Form (k::g))
    (m : setDef (supported A a) ∈ Δ) (o : ok A .z ∈ Δ) :
    RPrv M P 14 Δ ((rel A (.ex (pwr k) (setDef a))).up (pwr k)) :=
  .exHere (.andI (.hyp o) (supportedDef a m))

theorem exactGuard {Δ : Hyps (pwr k::g)} (a : Form (k::g))
    (m : setDef (supported A a) ∈ Δ) (o : ok A .z ∈ Δ) :
    RPrv M P 50 Δ ((rel A (.ex (pwr k) (setDef a))).up (pwr k)) :=
  (exactGuardSmall a m o).mono (by decide)

#print axioms exactGuard
end FiniteTypes.Guard
