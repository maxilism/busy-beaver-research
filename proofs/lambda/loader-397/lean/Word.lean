-- maxilism | CC BY 4.0 for original contributions
import Append
import Prefix

set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g}

def failures (u : Le n t) (x : VN g) (A : Form (word t::t::g)) :=
  bad A (extend u (.s x) .z)

/-- The word order only has to separate graphs at the requested length.
    Both length m and insertion key x are external numbers. -/
theorem wordAppend (u : Le n t) (x m : VN g) (A : Form (word t::t::g))
    (L : Form (word t::word t::t::n::g))
    (C : Form (t::word t::t::n::n::g)) (T : Form (t::t::t::n::n::g))
    (lo : high g ≤ 3)
    (w : max (max (sz A) (sz L)) (7*typeSlot t+31) + 40 ≤ M)
    (ab : RPrv M P d (more t Γ) (antisymmetric (orders L (plug m))))
    (base : RPrv M P d (start t Γ) (initial (shift (failures u x A) (wk n)) L))
    (step : Step M P d (stage t Γ) (shift (failures u x A) (thenR (wk n) (wk n)))
        (orders L (wk n)) (orders L (keepArg n n)) C T) :
    RPrv M P (max (max d 42 + 6) (2*(7*typeSlot t+31)+41)+5)
      Γ (.all t (total A (extend u (.s x) .z))) := by
  let B := failures u x A
  let K := orders L (plug m)
  have b : sz B ≤ max (sz A) (7*typeSlot t+31) + 10 := by
    have r := extendSize u (.s x : VN (t::g)) .z
    simp only [B,failures,bad,hasSet,sz,sz_setDef,cell,typeSlot] at *
    omega
  have k : sz K = sz L := sz_ren _ _
  have l : budget B L + 15 ≤ M := by
    simp only [budget,cell,typeSlot]; omega
  have h : sz (Form.all t (minimum B K)) ≤ M := by
    have r := minBound B K
    simp only [sz_all,cell,typeSlot] at r ⊢
    omega
  have f := prefixMinimum B L C T m lo l base step
  refine RPrv.have' _ h (f.mono (by omega)) ?_
  apply RPrv.allI
  refine RPrv.allE (a:=(minimum B K).ren (keepArg t t)) (.head _) .z ?_
  rw [again]
  have q : high (t::g) ≤ typeSlot (cell t) := by
    cases t <;> simp [high,typeSlot] <;> omega
  refine (appendGraph (d:=d) (e:=0) u (.s x) .z A K q ?_ ?_ (.hyp (.head _))).mono (by omega)
  · rwa [k]
  · exact ab.thin fun _ j => .tail _ (.tail _ j)

#print axioms wordAppend
end FiniteTypes.Ordered
