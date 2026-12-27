-- maxilism | CC BY 4.0 for original contributions
import SChart
import SMatch
import SFinal

/- Pointwise agreement on positive guards suffices, even for negative
   occurrences and quantification over arbitrary sorts. -/
set_option autoImplicit false
namespace FiniteTypes.Birth.Chart
open Lev BBZ.Free Ordered
variable {g h : Ctx} {i t : Lev} {M P d : Nat} {Γ : Hyps g} {A D : Chart t g}

inductive Aligned (M : Nat) : {g : Ctx} → Chart t g → Chart t g → Hyps g → Prop where
  | both {g : Ctx} {Γ : Hyps g} {S T : View t g} (w : 7*typeSlot t+1000 ≤ M) (e : works S T ∈ Γ) :
      Aligned M (here S) (here T) Γ
  | union {g : Ctx} {Γ : Hyps g} {R : Rule (cell t)} {B : V g (book (cell t))} (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ) :
      Aligned M (here (whole B)) (final R) Γ

namespace Aligned

theorem up (p : Aligned M A D Γ) (i : Lev) : Aligned M (A.ren (wk i)) (D.ren (wk i)) (more i Γ) := by
  cases p with
  | both w e =>
    have := more_mem i e
    rw [Form.up,worksRen] at this
    exact .both w this
  | union w j =>
    have := more_mem i j
    rw [Form.up,joinedRen] at this
    exact .union w this

theorem tests (p : Aligned M A D Γ) (x : V g (pwr i)) : RPrv M P 200 Γ ((A.test x).iffF (D.test x)) := by
  cases p with
  | both w e => exact permitMatch x w e
  | union w j => exact permitFinal x w j

theorem wraps (p : Aligned M A D Γ) {a b : Form (i::g)} (h : 200 ≤ d)
    (q : RPrv M P d (more i Γ) (a.iffF b)) :
    RPrv M P (d+10) (more i Γ) ((A.wrap i a).iffF (D.wrap i b)) := by
  cases i with
  | n => exact q.mono (by omega)
  | pwr i => exact andCoin (((p.up _).tests .z).mono h) q

theorem reads (p : Aligned M A D Γ) (a : Form g) :
    RPrv M P (200+20*sz a) Γ ((A.read a).iffF (D.read a)) := by
  induction a with
  | ar | mem => exact (sameCoin (d:=0) _).mono (by omega)
  | neg a f =>
    rw [read,read,sz]
    exact (negCoin (f p)).mono (by omega)
  | conj a b f r =>
    rw [read,read,sz]
    exact (andCoin (d:=200+20*max (sz a) (sz b)) ((f p).mono (by omega)) ((r p).mono (by omega))).mono (by omega)
  | ex i a f =>
    rw [read,read,sz]
    exact (exCoin (p.wraps (by omega) (f (p.up i)))).mono (by omega)

theorem exacts (p : Aligned M A D Γ) (a : Form (i::g)) :
    RPrv M P (200+20*sz a+10) (more i Γ) ((A.exactAt a).iffF (D.exactAt a)) :=
  p.wraps (by omega) ((p.up i).reads a)

theorem sets (p : Aligned M A D Γ) (x : V g (pwr i)) (a : Form (i::g)) :
    RPrv M P (200+20*sz a+26) Γ ((IsSet x (A.exactAt a)).iffF (IsSet x (D.exactAt a))) :=
  setCoin x (p.exacts a)

end Aligned
#print axioms Aligned.sets
end FiniteTypes.Birth.Chart
