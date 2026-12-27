-- maxilism | CC BY 4.0 for original contributions
import Minimum
import Pair

/- Word graphs use lifted numerical keys and Kuratowski pairs.
   Length and metadata are external numbers. The caller supplies the next key. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g : Ctx} {i t : Lev} {M P d e : Nat}

abbrev cell (t : Lev) := pwr (pwr t)
abbrev word (t : Lev) := pwr (cell t)

/-- Given a number x and a letter y, the new graph contains exactly the
    old cells and the pair (lift x,y). Existing keys are not deleted. -/
def extend (u : Le n t) (x : VN g) (y : V g t) : Form (cell t::word t::g) :=
  (Form.mem (.s .z) .z).or
    (.ex t ((Emb u .z (.s (.s (.s x)))).conj (Pair (.s .z) .z (.s (.s (.s y))))))

theorem extendSize (u : Le n t) (x : VN g) (y : V g t) :
    sz (extend u x y) ≤ 7*typeSlot t + 31 := by
  have a := sz_Emb u (.z : V (t::cell t::word t::g) t) (.s (.s (.s x)))
  have b := sz_Pair (.s .z : V (t::cell t::word t::g) (cell t)) .z (.s (.s (.s y)))
  simp only [extend, sz_or, sz, cell, typeSlot] at *
  omega

/-- An ordered class of existing graphs suffices. If x is the fresh next
    key in a word, this realizes append. There is no product-order requirement. -/
theorem appendGraph {Γ : Hyps g} (u : Le n t) (x : VN g) (y : V g t)
    (A : Form (word t::g)) (L : Form (word t::word t::g))
    (lo : high g ≤ typeSlot (cell t))
    (w : max (max (sz A) (sz L)) (7*typeSlot t + 31) + 40 ≤ M)
    (ab : RPrv M P d Γ (antisymmetric L))
    (mn : RPrv M P e Γ (minimum (bad A (extend u x y)) L)) :
    RPrv M P (max d (max e (2*(7*typeSlot t+31)+39)+1)+1) Γ (total A (extend u x y)) := by
  have b := extendSize u x y
  have s := dep_sz (extend u x y)
  refine (ordered A (extend u x y) L lo ?_ ab mn).mono (by omega)
  simp only [size, cell, typeSlot] at *
  omega

/-- Directly using the old word as a parameter in a collect of its own
    type is rejected, even allowing arbitrary renamings of the lower context. -/
theorem copyIllegal (k : Lev) :
    ¬Low (typeSlot k) (.mem (.s .z) (.z : V [k,pwr k] k)) := by
  rintro ⟨h,b,ρ,small,eq⟩
  cases b with
  | @mem _ j x v =>
    simp only [Form.ren] at eq
    have arg : j = k := by injection eq
    subst j
    cases x with
    | s x =>
      have b := high_var x
      simp only [typeSlot] at b
      omega
  | _ => cases eq

#print axioms appendGraph
#print axioms copyIllegal
end FiniteTypes.Ordered
