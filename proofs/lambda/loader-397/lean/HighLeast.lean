-- maxilism | CC BY 4.0 for original contributions
import HighDomain
import HighUnion

/- Minimum for arbitrary definable subclasses with numerical parameters,
   followed by the union argument for all internal sets of words. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]}

theorem slotBound (S : Form [t]) (T : Form [t,t]) :
    7*typeSlot t+100 ≤ scale S T :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem wordsSize (S : Form [t]) (T : Form [t,t]) (m : VN g) :
    sz (words S m) ≤ scale S T + 27 := by
  have h : limit S ≤ scale S T := Nat.le_max_left _ _
  exact Nat.le_trans (graphSize _ _ _) (by omega)

theorem OrderedOn.pointwise (o : OrderedOn Γ S T) (m : VN g) (w : scale S T + 16 ≤ M) :
    RPrv M P 37 Γ (.all n (transitive (turn (index S T m)))) := by
  rw [turnIndex]
  refine allLetterTrans (d:=0) _ _ ?_ (.hyp (o.up n).trans)
  have a : sz (order (g:=n::g) T) = sz T := sz_ren _ _
  have b := slotBound S T
  unfold scale at *; omega

theorem OrderedOn.advance (o : OrderedOn Γ S T) (m j k : VN g) (F : Form (word t::g))
    (lo : high g ≤ 3) (w : max (scale S T) (sz F) + 90 ≤ M) (s : succF j k ∈ Γ) :
    RPrv M P 98 (minimum ((words S m).conj F) (compareWords S T m j)::Γ)
      (minimum ((words S m).conj F) (compareWords S T m k)) := by
  let B := (words S m).conj F
  let X := first B (compareWords S T m j)
  have a := wordsSize S T m
  have b := indexSize S T m
  have c := slotBound S T
  have r : typeSlot (word t) ≤ scale S T := by simp only [typeSlot]; omega
  have f : sz B ≤ max (scale S T) (sz F) + 28 := by simp only [B,sz]; omega
  have x : sz X ≤ max (scale S T) (sz F) + 46 := by
    have h := compareSize S T m j
    refine Nat.le_trans (firstBound B _) ?_
    omega
  have u : sz (coordAt S m j) ≤ limit S + 1 := fiberSize _ _ _ _
  have v : limit S ≤ scale S T := Nat.le_max_left _ _
  have p : sz (order (g:=g) T) ≤ scale S T := by
    unfold order binary scale; rw [sz_ren]; exact Nat.le_max_right _ _
  refine (lexMove (d:=92) (words S m) F (index S T m) j k
    (coordAt S m j) (order T) s ?_ (indexAt S T m j) ?_ ?_ ?_).run
  · unfold B at f; simp only [typeSlot] at r ⊢; omega
  · exact (o.pointwise m (by omega)).mono (by decide)
  · have l : sz (covered (words S m) (coordAt S m j)) ≤ M := by
      simp only [covered,sz_all,sz_imp,sz,typeSlot]; omega
    refine RPrv.have' _ l ((coverage S m j).mono (by decide)) ?_
    exact (subsetCover (words S m) F _ _ (.head _)).mono (by decide)
  · exact o.imageMin m j X (Nat.le_trans lo (typeSlot_pos t)) (by omega)

def opt (S : Form [t]) (T : Form [t,t]) (m j : VN g) (F : Form (word t::g)) :=
  minimum ((words S m).conj F) (compareWords S T m j)

theorem optRen (S : Form [t]) (T : Form [t,t]) (m j : VN g) (F : Form (word t::g)) (ρ : Ren g h) :
    (opt S T m j F).ren ρ = opt S T (ρ m) (ρ j) (F.ren (lift (word t) ρ)) := by
  unfold opt
  rw [minRen]
  change minimum (((words S m).ren (lift (word t) ρ)).conj _) (binary _ ρ) = _
  rw [wordsRen, compareRen]

theorem optSize (S : Form [t]) (T : Form [t,t]) (m j : VN g) (F : Form (word t::g)) :
    sz (opt S T m j F) ≤ max (scale S T) (sz F) + 50 := by
  have a := wordsSize S T m
  have b := compareSize S T m j
  have c := slotBound S T
  refine Nat.le_trans (minBound _ _) ?_
  simp only [sz,typeSlot]; omega

theorem OrderedOn.subMinimum (o : OrderedOn Γ S T) (m x : VN g) (F : Form (word t::g))
    (lo : high g ≤ 3) (w : max (scale S T) (sz F)+90 ≤ M) :
    RPrv M P 99 Γ (opt S T m x F) := by
  let k := word t
  let B := F.ren (keepArg k n)
  let a := opt S T (.s m) (.z : VN (n::g)) B
  have b : sz B = sz F := sz_ren _ _
  have r : sz a + 1 ≤ M := by
    have h := optSize S T (.s m) (.z : VN (n::g)) B
    unfold a; omega
  have e : a.atV x = opt S T m x F := by
    unfold Form.atV a B
    rw [optRen,ren_ren]
    have q : F.ren (fun v => lift k (plug x) (keepArg k n v)) = F := by
      exact Form.ident _ _ (by intro i v; cases v <;> rfl)
    rw [q]; rfl
  rw [← e]
  refine RPrv.induct a x (.here _ lo) r ?_ ?_
  · let A := words S (.s m : VN (n::g))
    let L := compareWords S T (.s m) (.z : VN (n::g))
    have l : sz (initial (A.conj B) L) ≤ M := by
      have h : sz A ≤ scale S T + 27 := wordsSize S T _
      have f : sz L ≤ scale S T + 39 := compareSize S T _ _
      have c := slotBound S T
      simp only [initial,beats,sz,sz_imp,sz_all,sz_ren,typeSlot]; omega
    refine RPrv.have' _ l ((lexZero A B (index S T (.s m)) .z (.head _)).mono (by decide)) ?_
    exact (initialMin _ _ (.head _)).mono (by decide)
  · unfold a Form.up
    rw [optRen,optRen]
    have h : B.ren (lift k (keepArg n n)) = B.ren (lift k (wk n)) := by
      unfold B
      exact ren_two _ _ _ _ _ (by intro i v; cases v <;> rfl)
    rw [h]
    let H := B.ren (lift k (wk n))
    let O := (o.up n).up n
    refine ((O.add (succF (.s .z) .z)).advance (.s (.s m)) (.s .z) .z H
      (by simp [high,typeSlot,lo]) ?_ (.head _)).thin ?_
    · simpa only [H,sz_ren,b] using w
    · intro f j
      rcases List.mem_cons.mp j with rfl|j
      · exact .tail _ (.head _)
      rcases List.mem_cons.mp j with rfl|j
      · exact .head _
      · exact .tail _ (.tail _ j)

theorem OrderedOn.setMin (o : OrderedOn Γ S T) (m : VN g)
    (lo : high g ≤ 3) (w : scale S T + 142 ≤ M) :
    RPrv M P 100 Γ (allMin (words S m) (compareWords S T m m)) := by
  let A := words S m
  let L := compareWords S T m m
  have u : sz A ≤ scale S T + 27 := wordsSize S T _
  have v : sz L ≤ scale S T + 39 := compareSize S T _ _
  have a := slotBound S T
  have h : typeSlot (word t) ≤ scale S T := by simp only [typeSlot]; omega
  have b : sz (counter A L) ≤ scale S T + 52 := by
    refine Nat.le_trans (counterSize A L) ?_
    omega
  have c : sz (counterBody A L) ≤ scale S T + 52 := by
    simp only [counter,sz] at b; omega
  have r := minBound (counter A L) L
  refine RPrv.have' _ (show sz (minimum (counter A L) L) ≤ M from by omega)
    (o.subMinimum m m (counterBody A L) lo (by omega)) ?_
  exact (fromCounter A L (by omega) (.head _)).mono (by decide)

#print axioms OrderedOn.subMinimum
#print axioms OrderedOn.setMin
end FiniteTypes.Ordered.High
