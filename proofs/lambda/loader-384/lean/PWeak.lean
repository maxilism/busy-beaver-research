-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import ColdSaved
import PFocus
set_option autoImplicit false
namespace BBZ.DOne.Port384.Weak
open Phys
open Ghost384.Saved (Tight Wide quad fresh)
open Udigit (tm_zero Later tm tm_lt)
section
variable [L : Ladder] {o K h n m x z i j : Nat} {T U A C : Tab} {t : Row}
structure Record (o K : Nat) (T : Tab) (n : Nat) : Prop where
  head : Head T
  rng : ∀ {x j}, Nam o T x j → 0 < j ∧ j < K
  cur : ∀ {x j}, Nam o T x j → Wide n (pl o j) x
  tight : Lead o T → ∀ {x j}, Nam o T x j → Tight n (pl o j) x
  saved : ∀ {z i}, Dn o T z i → 0 < i ∧ i < K ∧ Tight n (pl o i) z

theorem Record.empty : Record o K [] n := by
  refine ⟨.mk (fun _ _ e => nomatch e) (fun _ m => nomatch m),?_,?_,?_,?_⟩
  · intro _ _ e; exact (nam_nil e).elim
  · intro _ _ e; exact (nam_nil e).elim
  · intro _ _ _ e; exact (nam_nil e).elim
  · intro _ _ e; exact (dn_nil e).elim

end
end BBZ.DOne.Port384.Weak
