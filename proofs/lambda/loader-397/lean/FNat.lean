-- maxilism | CC BY 4.0
import FWorld

/-! Number predicates in hzyhhzy’s finite-order calculus. -/
set_option autoImplicit false
namespace BBZ.Free
open FiniteTypes FiniteTypes.Lev
variable {g b : Ctx}

def zeroIn (X : V g (pwr n)) : Form g :=
  .neg (.ex n (.conj (zeroF .z) (.neg (.mem (.s X) .z))))
def stepIn (X : V g (pwr n)) : Form g :=
  .neg (.ex n (.ex n (.conj (succF (.s .z) .z)
    (.conj (.mem (.s (.s X)) (.s .z)) (.neg (.mem (.s (.s X)) .z))))))
def progF (X : V g (pwr n)) : Form g := .conj (zeroIn X) (stepIn X)
/-- x lies in every set that contains 0 and is closed under successor. -/
def isN (x : VN g) : Form g :=
  .neg (.ex (pwr n) (.conj (progF .z) (.neg (.mem .z (.s x)))))

theorem isN_ren (ρ : Ren g b) (x : VN g) : (isN x).ren ρ = isN (ρ x) := rfl

theorem rank_isN (x : VN g) : rank (isN x) = 3 := rfl

end BBZ.Free
