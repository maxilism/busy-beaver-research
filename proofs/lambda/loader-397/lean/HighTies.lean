-- maxilism | CC BY 4.0 for original contributions
import HighShort
import HighCombine
import HighSlice

/- A tie in the length order puts the middle word in the same slice
   as the two endpoints, where fixed-length transitivity applies. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]} {p q r : V g (word t)} {m : VN g}

private theorem atLength (o : OrderedOn Γ S T) (w : scale S T+160 ≤ M)
    (ρ : Ren h g) (a : graph S p m ∈ Γ) (b : graph S r m ∈ Γ)
    (e : (shorter S).ren (put (put ρ p) q) ∈ Γ)
    (f : (shorter S).ren (put (put ρ q) p) ∈ Γ)
    (u : (onSlice S T).ren (put (put ρ p) q) ∈ Γ)
    (v : (onSlice S T).ren (put (put ρ q) r) ∈ Γ) :
    RPrv M P (100*typeSlot t+2*limit S+676) Γ (point S T m p r) := by
  rw [shorterAt] at e f
  rw [onSliceAt] at u v
  have l : limit S+40 ≤ M := by unfold scale at w; omega
  have bound (x y : V g (word t)) : sz (point S T m x y) ≤ M := by
    unfold point
    rw [sz_ren]
    exact Nat.le_trans (compareSize _ _ _ _) (by omega)
  refine RPrv.have' _ (Nat.le_trans (graphSize S q m) (by omega))
    ((tiedLength l a e f).mono (by omega)) ?_
  refine RPrv.have' _ (bound p q)
    ((sliceE (.tail _ u) (.tail _ a) (.head _)).mono (by omega)) ?_
  refine RPrv.have' _ (bound q r)
    ((sliceE (.tail _ (.tail _ v)) (.tail _ (.head _)) (.tail _ (.tail _ b))).mono (by omega)) ?_
  exact ((((o.add _).add _).add _).pointTrans (by omega)
    (.tail _ (.head _)) (.head _)).mono (by omega)

theorem OrderedOn.ties (o : OrderedOn Γ S T) (w : scale S T+160 ≤ M) :
    RPrv M P (100*typeSlot t+2*limit S+700) Γ (ties (shorter S) (onSlice S T)) := by
  let k := word t
  let ρ : Ren g (k::k::k::g) := thenR (wk k) (thenR (wk k) (wk k))
  let mid : V (k::k::k::g) k := .s .z
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.allI
  rw [tieBodyEq]
  iterate 6 apply RPrv.impI
  rw [onSliceAt S T ρ (.s (.s .z)) .z]
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  have o' := ((o.up k).up k).up k
  refine atLength (q:=.s mid) (((((((((o'.add _).add _).add _).add _).add _).add _).up n).add _).add _)
    w (above n ρ) (.tail _ (.head _)) (.head _) ?_ ?_ ?_ ?_
  · exact .tail _ (.tail _ (up₂ n (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · exact .tail _ (.tail _ (up₂ n (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact .tail _ (.tail _ (up₂ n (.tail _ (.head _))))
  · exact .tail _ (.tail _ (up₂ n (.head _)))

#print axioms OrderedOn.ties
end FiniteTypes.Ordered.High
