-- maxilism | CC BY 4.0 for original contributions
import HighLeast

set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]} {p q r : V g (word t)} {m : VN g}

def point (S : Form [t]) (T : Form [t,t]) (m : VN g) (p q : V g (word t)) :=
  (compareWords S T m m).ren (put (put idR p) q)

def onSlice (S : Form [t]) (T : Form [t,t]) : Form (word t::word t::g) :=
  .all n ((graph S (.s (.s .z)) .z).imp ((graph S (.s .z) .z).imp
    (point S T .z (.s (.s .z)) (.s .z))))

theorem pointAt (S : Form [t]) (T : Form [t,t]) (m : VN g) (ρ : Ren g h)
    (p q : V h (word t)) :
    (compareWords S T m m).ren (put (put ρ p) q) = point S T (ρ m) p q := by
  unfold point
  rw [← compareRen S T m m ρ]
  unfold binary
  rw [ren_ren]
  apply ren_ext
  intro j v
  cases v with
  | z => rfl
  | s v => cases v <;> rfl

theorem pointRen (S : Form [t]) (T : Form [t,t]) (m : VN g) (p q : V g (word t)) (ρ : Ren g h) :
    (point S T m p q).ren ρ = point S T (ρ m) (ρ p) (ρ q) := by
  unfold point
  rw [ren_ren]
  exact Eq.trans (ren_ext _ _ (put (put ρ (ρ p)) (ρ q)) (by
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl)) (pointAt _ _ _ _ _ _)

theorem onSliceAt (S : Form [t]) (T : Form [t,t]) (ρ : Ren g h) (p q : V h (word t)) :
    (onSlice S T).ren (put (put ρ p) q) =
      .all n ((graph S (.s p) .z).imp ((graph S (.s q) .z).imp
        (point S T .z (.s p) (.s q)))) := by
  simp only [onSlice,allRen,impRen,graphRen,pointRen]; rfl

theorem onSliceRen (S : Form [t]) (T : Form [t,t]) (ρ : Ren g h) :
    binary (onSlice S T) ρ = onSlice S T := by
  simp only [binary,onSlice,allRen,impRen,graphRen,pointRen]; rfl

theorem sliceSize (S : Form [t]) (T : Form [t,t]) :
    sz (onSlice (g:=g) S T) ≤ scale S T + 48 := by
  let u := word t
  let h := n::u::u::g
  have a := graphSize S (.s (.s .z) : V h u) .z
  have b := graphSize S (.s .z : V h u) .z
  have c := compareSize S T (.z : VN h) .z
  have l : limit S ≤ scale S T := Nat.le_max_left _ _
  simp only [onSlice,point,sz_ren,sz_all,sz_imp,typeSlot]; omega

theorem OrderedOn.lexChain (o : OrderedOn Γ S T) (m : VN g) (w : scale S T+100 ≤ M) :
    RPrv M P 46 Γ (transitive (compareWords S T m m)) := by
  have i := indexSize S T m
  have r := slotBound S T
  have a : sz (Form.all n (transitive (turn (index S T m)))) ≤ M := by
    simp only [transitive,across,turn,sz_all,sz_up,sz_imp,sz_ren,typeSlot]; omega
  refine RPrv.have' _ a ((o.pointwise _ (by omega)).mono (by decide)) ?_
  exact lexTrans _ _ _ (by omega) (.head _)

theorem chainSize (S : Form [t]) (T : Form [t,t]) (m : VN g) :
    sz (transitive (compareWords S T m m)) ≤ scale S T+56 := by
  have l := compareSize S T m m
  have b := slotBound S T
  simp only [transitive,across,sz_all,sz_up,sz_imp,sz_ren,typeSlot]; omega

theorem OrderedOn.pointTrans (o : OrderedOn Γ S T) (w : scale S T+100 ≤ M)
    (a : point S T m p q ∈ Γ) (b : point S T m q r ∈ Γ) :
    RPrv M P 60 Γ (point S T m p r) := by
  let L := compareWords S T m m
  refine RPrv.have' _ (Nat.le_trans (chainSize S T m) (by omega))
    ((o.lexChain m w).mono (by decide)) ?_
  refine chain L idR p q r ?_ (.tail _ a) (.hyp (.tail _ b))
  rw [renId]; exact .head _

theorem pointUp (k : Lev) (a : point S T m p q ∈ Γ) :
    point S T (.s m) (.s p) (.s q) ∈ more k Γ := by
  have b := more_mem k a
  unfold Form.up at b
  rwa [pointRen] at b

theorem sliceE (a : Form.all n ((graph S (.s p) .z).imp ((graph S (.s q) .z).imp
    (point S T .z (.s p) (.s q)))) ∈ Γ) (b : graph S p m ∈ Γ) (c : graph S q m ∈ Γ) :
    RPrv M P 5 Γ (point S T m p q) := by
  refine RPrv.allE a m ?_
  simp only [Form.atV,impRen,graphRen,pointRen]
  exact RPrv.impE (.head _) (.hyp (.tail _ b))
    (.mp (.head _) (.hyp (.tail _ (.tail _ c))))

#print axioms OrderedOn.pointTrans
end FiniteTypes.Ordered.High
