-- maxilism | CC BY 4.0 for original contributions
import HighShort
import HighCombine
import HighPoint

/- A comparison in the length order supplies its own witness.
   A two-way tie then puts both graphs in the same fixed-length order. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]} {p q : V g (word t)} {m : VN g}

private theorem tieOnSlice (o : OrderedOn Γ S T) (w : scale S T+160 ≤ M)
    (ρ : Ren h g) (a : graph S p m ∈ Γ)
    (e : (shorter S).ren (put (put ρ p) q) ∈ Γ)
    (f : (shorter S).ren (put (put ρ q) p) ∈ Γ)
    (u : (onSlice S T).ren (put (put ρ p) q) ∈ Γ)
    (v : (onSlice S T).ren (put (put ρ q) p) ∈ Γ) :
    RPrv M P (100*typeSlot t+2*limit S+503) Γ (same q p) := by
  rw [shorterAt] at e f
  rw [onSliceAt] at u v
  have l : limit S+40 ≤ M := by unfold scale at w; omega
  refine RPrv.have' _ (Nat.le_trans (graphSize S q m) (by omega))
    ((tiedLength l a e f).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (pointSize S T m p q) (by omega))
    ((sliceE (.tail _ u) (.tail _ a) (.head _)).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (pointSize S T m q p) (by omega))
    ((sliceE (.tail _ (.tail _ v)) (.tail _ (.head _)) (.tail _ (.tail _ a))).mono (by omega)) ?_
  exact ((((o.add _).add _).add _).pointAnti (by omega)
    (.tail _ (.head _)) (.head _)).mono (by omega)

private theorem recoverSlice (o : OrderedOn Γ S T) (w : scale S T+160 ≤ M)
    (ρ : Ren h g)
    (e : (shorter S).ren (put (put ρ p) q) ∈ Γ)
    (f : (shorter S).ren (put (put ρ q) p) ∈ Γ)
    (u : (onSlice S T).ren (put (put ρ p) q) ∈ Γ)
    (v : (onSlice S T).ren (put (put ρ q) p) ∈ Γ) :
    RPrv M P (100*typeSlot t+2*limit S+505) Γ (same q p) := by
  have b := e
  rw [shorterAt] at b
  refine RPrv.exE (a:=via (lengths S p) (lengths S q) natOrder) b ?_
  refine RPrv.andE (a:=lengths S p) (b:=.all n (beats (lengths S q) natOrder)) (.head _) ?_
  refine tieOnSlice (m:=.z) (p:=.s p) (q:=.s q) ((((o.up n).add _).add _).add _)
    w (above n ρ) (.head _) ?_ ?_ ?_ ?_
  · exact .tail _ (.tail _ (.tail _ (up₂ n e)))
  · exact .tail _ (.tail _ (.tail _ (up₂ n f)))
  · exact .tail _ (.tail _ (.tail _ (up₂ n u)))
  · exact .tail _ (.tail _ (.tail _ (up₂ n v)))

theorem OrderedOn.shortAnti (o : OrderedOn Γ S T) (w : scale S T+160 ≤ M) :
    RPrv M P (100*typeSlot t+2*limit S+750) Γ (anti (combine (shorter S) (onSlice S T))) := by
  let k := word t
  let L := shorter (g:=g) S
  let D := onSlice (g:=g) S T
  let ρ : Ren g (k::k::g) := thenR (wk k) (wk k)
  let x : V (k::k::g) k := .s .z
  let y : V (k::k::g) k := .z
  have a : combine L D = (L.ren (put (put ρ x) y)).conj
      ((L.ren (put (put ρ y) x)).imp (D.ren (put (put ρ x) y))) := by
    rw [← combineAt]
    symm
    apply Form.ident
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have b : (combine L D).ren exchange = (L.ren (put (put ρ y) x)).conj
      ((L.ren (put (put ρ x) y)).imp (D.ren (put (put ρ y) x))) :=
    combineAt L D ρ y x
  apply RPrv.allI
  apply RPrv.allI
  rw [b,a]
  apply RPrv.impI
  refine RPrv.andE (.head _) ?_
  refine RPrv.andE (.head _) ?_
  refine RPrv.andE (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine RPrv.impE (.tail _ (.tail _ (.tail _ (.head _)))) (.hyp (.head _)) ?_
  refine RPrv.impE (.tail _ (.tail _ (.head _))) (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  have r := (o.up k).up k
  refine (recoverSlice (p:=x) (q:=y) (((((((((r.add _).add _).add _).add _).add _).add _).add _).add _).add _)
    w ρ ?_ ?_ (.tail _ (.head _)) (.head _)).mono (by omega)
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.head _))

#print axioms OrderedOn.shortAnti
end FiniteTypes.Ordered.High
