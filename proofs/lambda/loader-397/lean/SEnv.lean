-- maxilism | CC BY 4.0 for original contributions
import SLoop
import SFinal

/- Move the template parameters across the witness and book binders.
   Numerical coordinates are unrestricted. For positive sorts the
   environment supplies the guard, realized by the whole joined book. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {t : Lev} {K H M P : Nat} {R : Rule (cell t)}

theorem permitsEnv {a : Guard.Template K H} {Δ : Hyps (book (cell t)::pwr a.el::a.ctx)}
    (w : scale R+1000 ≤ M) (s : ∀ b ∈ exactHyps R a, b.up (book (cell t)) ∈ Δ)
    (j : joined R .z ∈ Δ) :
    permits (whole .z) (thenR (wk (pwr a.el)) (wk (book (cell t)))) Δ M P := by
  intro i x
  cases i with
  | n => exact .arith fun _ _ => True.intro
  | pwr i =>
    have b := s _ (.tail _ (more_mem (pwr a.el) (Guard.envCovers (guards R) a.ctx x)))
    simp only [Form.up,Guard.okRen] at b
    let y := (.s (.s x) : V (book (cell t)::pwr a.el::a.ctx) (pwr i))
    have f : RPrv M P 200 Δ (((whole .z).permit y).iffF (Guard.ok (guards R) y)) := permitFinal y w j
    refine RPrv.have' _ ?_ (f.mono (by decide)) (RPrv.iff2 (.head _) (.hyp (.tail _ b)))
    have p := (whole .z).permitSize y
    have q := guardsSize R i
    rw [sz_iff,Guard.okSize]; unfold scale at *; omega

#print axioms permitsEnv
end FiniteTypes.Birth
