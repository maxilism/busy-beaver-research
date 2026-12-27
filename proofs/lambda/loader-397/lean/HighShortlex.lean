-- maxilism | CC BY 4.0 for original contributions
import HighAnti
import HighTies
import HighSliceMin
import HighTotal

/- Minimize the length first. Among length winners, minimize within a
   fixed length. The resulting order is independent of any length parameter. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]}

def shortlex (S : Form [t]) (T : Form [t,t]) : Form (word t::word t::g) :=
  combine (shorter S) (onSlice S T)

theorem shortlexRen (S : Form [t]) (T : Form [t,t]) (ρ : Ren g h) :
    binary (shortlex S T) ρ = shortlex S T := by
  unfold shortlex
  rw [combineRen,shorterRen,onSliceRen]

theorem shortlexSize (S : Form [t]) (T : Form [t,t]) :
    sz (shortlex (g:=g) S T) ≤ scale S T + 52 := by
  have a := shorterSize (g:=g) S
  have b := sliceSize (g:=g) S T
  have c : limit S ≤ scale S T := Nat.le_max_left _ _
  exact Nat.le_trans (combineSize _ _) (by omega)

theorem transSize (A : Form (t::t::g)) :
    sz (transitive A) ≤ max (typeSlot t) (sz A)+16 := by
  simp only [transitive,across,sz_all,sz_up,sz_imp,sz_ren]; omega

theorem advanceSize (L D K : Form (t::t::g)) :
    sz (advances L D K) ≤ max (max (typeSlot t) (sz K)) (max (sz L) (sz D))+18 := by
  simp only [advances,follows,sz_all,sz_imp,sz_ren]; omega

theorem wordSlot (S : Form [t]) (T : Form [t,t]) : typeSlot (word t) ≤ scale S T := by
  have a := slotBound S T
  simp only [typeSlot]; omega

theorem OrderedOn.shortChain (o : OrderedOn Γ S T) (w : scale S T+160 ≤ M) :
    RPrv M P (100*typeSlot t+2*limit S+702) Γ (transitive (shortlex S T)) := by
  let L := shorter (g:=g) S
  let D := onSlice (g:=g) S T
  have u : limit S ≤ scale S T := Nat.le_max_left _ _
  have r : typeSlot (word t) ≤ scale S T := wordSlot S T
  have l : sz L ≤ limit S + 40 := shorterSize S
  have a : sz D ≤ scale S T + 48 := sliceSize _ _
  refine RPrv.have' _ (Nat.le_trans (transSize L) (by omega))
    ((shortTrans S (by omega)).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (tiesSize L D) (by omega))
    ((o.add _).ties w) ?_
  exact (transCombine L D (by omega) (.tail _ (.head _)) (.head _)).mono (by omega)

theorem OrderedOn.shortMin (o : OrderedOn Γ S T) (F : Form (word t::g))
    (lo : high g ≤ 3) (w : max (scale S T) (sz F)+140 ≤ M) :
    RPrv M P (100*typeSlot t+391) Γ (minimum ((anyWords S).conj F) (shortlex S T)) := by
  let B := (anyWords S).conj F
  let L := shorter (g:=g) S
  let D := onSlice (g:=g) S T
  let K := shortlex (g:=g) S T
  have u : limit S ≤ scale S T := Nat.le_max_left _ _
  have r : typeSlot (word t) ≤ scale S T := wordSlot S T
  have l : sz L ≤ limit S + 40 := shorterSize S
  have a : sz D ≤ scale S T + 48 := sliceSize _ _
  have k : sz K ≤ scale S T + 52 := shortlexSize _ _
  have b : sz B ≤ max (scale S T) (sz F) + 41 := by
    have h := anyWordsSize (g:=g) S
    simp only [B,sz]; omega
  have e : sz (first B L) ≤ max (limit S) (sz F) + 48 := eligibleSize S F
  refine RPrv.have' _ (Nat.le_trans (transSize L) (by omega))
    ((shortTrans S (by omega)).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (advanceSize L D K) (by omega))
    ((combineAdv L D).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (minBound B L) (by omega))
    ((lengthMin S F lo (by omega)).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (minBound (first B L) D) (by omega))
    ((((o.add _).add _).add _).sliceMin F lo w) ?_
  exact (refineMinimum B L D K (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.head _) (by omega)).mono (by omega)

theorem OrderedOn.allWordMin (o : OrderedOn Γ S T) (lo : high g ≤ 3) (w : scale S T+205 ≤ M) :
    RPrv M P (100*typeSlot t+392) Γ (allMin (anyWords S) (shortlex S T)) := by
  let A := anyWords (g:=g) S
  let K := shortlex (g:=g) S T
  have u : limit S ≤ scale S T := Nat.le_max_left _ _
  have r : typeSlot (word t) ≤ scale S T := wordSlot S T
  have a : sz A ≤ limit S + 40 := anyWordsSize S
  have k : sz K ≤ scale S T + 52 := shortlexSize _ _
  have b : sz (counter A K) ≤ scale S T + 65 :=
    Nat.le_trans (counterSize _ _) (by omega)
  have f : sz (counterBody A K) ≤ scale S T + 65 := by
    simp only [counter,sz] at b; omega
  refine RPrv.have' _ (Nat.le_trans (minBound (counter A K) K) (by omega))
    (o.shortMin (counterBody A K) lo (by omega)) ?_
  exact (fromCounter A K (by omega) (.head _)).mono (by omega)

theorem OrderedOn.comparable (o : OrderedOn Γ S T) (lo : high g ≤ 3) (w : scale S T+205 ≤ M) :
    RPrv M P (100*typeSlot t+2*scale S T+393) Γ (totalOn (anyWords S) (shortlex S T)) := by
  let A := anyWords (g:=g) S
  let K := shortlex (g:=g) S T
  have u : limit S ≤ scale S T := Nat.le_max_left _ _
  have r : typeSlot (word t) ≤ scale S T := wordSlot S T
  have a : sz A ≤ limit S + 40 := anyWordsSize S
  have k : sz K ≤ scale S T + 52 := shortlexSize _ _
  refine RPrv.have' _ (Nat.le_trans (allMinSize A K) (by omega))
    ((o.allWordMin lo w).mono (by omega)) ?_
  exact (totalFromMin A K (by omega) (.head _)).mono (by omega)

#print axioms OrderedOn.shortChain
#print axioms OrderedOn.allWordMin
#print axioms OrderedOn.comparable
end FiniteTypes.Ordered.High
