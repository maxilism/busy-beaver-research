-- maxilism | CC BY 4.0 for original contributions
import BTag
import BAlphabet

/- Closed guard and comparison at one sort, pulled back by the tag. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
open Ordered.High (allowed order raiseSlot)
variable {g h : Ctx} {j t : Lev}

def field (R : Rule (cell t)) (u : Le j t) (x : V g j) :=
  Form.ex (cell t) ((tag u .z (.s x)).conj (member R .z))

def precedes (R : Rule (cell t)) (u : Le j t) (x y : V g j) :=
  Form.ex (cell t) (.ex (cell t) ((tag u (.s .z) (.s (.s x))).conj
    ((tag u .z (.s (.s y))).conj (labelLe R (.s .z) .z))))

def domain (R : Rule (cell t)) (u : Le j t) : Form [j] := field R u .z

def compareOn (R : Rule (cell t)) (u : Le j t) : Form [j,j] := precedes R u (.s .z) .z

def scale (R : Rule (cell t)) := cost R + 7*typeSlot t + 220

theorem fieldRen (R : Rule (cell t)) (u : Le j t) (x : V g j) (ρ : Ren g h) :
    (field R u x).ren ρ = field R u (ρ x) := by
  simp only [field,Form.ren,tagRen,memberRen]; rfl

theorem precedesRen (R : Rule (cell t)) (u : Le j t) (x y : V g j) (ρ : Ren g h) :
    (precedes R u x y).ren ρ = precedes R u (ρ x) (ρ y) := by
  simp only [precedes,Form.ren,tagRen,labelLeRen]; rfl

theorem domainAt (R : Rule (cell t)) (u : Le j t) (x : V g j) :
    allowed (domain R u) x = field R u x := by rw [allowed,domain,fieldRen]; rfl

theorem compareHere (R : Rule (cell t)) (u : Le j t) :
    order (g:=g) (compareOn R u) = precedes R u (.s .z) .z := by
  rw [order,binary,compareOn,precedesRen]; rfl

theorem fieldSize (R : Rule (cell t)) (u : Le j t) (x : V g j) : sz (field R u x) ≤ scale R := by
  have := tagSize u (.z : V (cell t::g) (cell t)) (.s x)
  have := memberSize R (.z : V (cell t::g) (cell t))
  simp only [field,sz,scale,cell,typeSlot]; omega

theorem precedesSize (R : Rule (cell t)) (u : Le j t) (x y : V g j) :
    sz (precedes R u x y) ≤ scale R := by
  have := tagSize u (.s .z : V (cell t::cell t::g) (cell t)) (.s (.s x))
  have := tagSize u (.z : V (cell t::cell t::g) (cell t)) (.s (.s y))
  have := labelLeSize R (.s .z) (.z : V (cell t::cell t::g) (cell t))
  simp only [precedes,sz,scale,cell,typeSlot]; omega

theorem pullSize (R : Rule (cell t)) (u : Le j t) :
    High.scale (domain R u) (compareOn R u) ≤ scale R := by
  have p : sz (domain R u) ≤ scale R := fieldSize R u _
  have q : sz (compareOn R u) ≤ scale R := precedesSize R u _ _
  have := raiseSlot u
  simp only [High.scale,High.limit,scale] at *; omega

#print axioms pullSize
end FiniteTypes.Birth
