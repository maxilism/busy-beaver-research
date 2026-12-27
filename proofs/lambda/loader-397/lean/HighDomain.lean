-- maxilism | CC BY 4.0 for original contributions
import HighSeparate
import HighWO
import HighImage

/- Fixed length words. S and T are closed formulas for alphabet membership
   and comparison. All other parameters of the graph are numerical. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g}

def words (S : Form [t]) (m : VN g) : Form (word t::g) := graph S .z (.s m)
def coords (S : Form [t]) (m : VN g) : Form (t::word t::n::g) := coordAt S (.s m) .z
def index (S : Form [t]) (T : Form [t,t]) (m : VN g) :=
  indexed (byLetter (coords S m) (order T))
def compareWords (S : Form [t]) (T : Form [t,t]) (m j : VN g) :=
  lex (words S m) (index S T m) j

theorem wordsRen (S : Form [t]) (m : VN g) (ρ : Ren g h) :
    (words S m).ren (lift (word t) ρ) = words S (ρ m) := by
  simp only [words,graphRen]; rfl

theorem indexEq (S : Form [t]) (T : Form [t,t]) (m : VN g) : index S T m =
    ahead S T (.s (.s .z)) (.s .z) (.s (.s (.s m))) (.z : VN (n::word t::word t::g)) := by
  unfold index indexed
  rw [letterAt]
  rw [show ∀ {a b} (ρ : Ren a b), (order T).ren (lift t (lift t ρ)) = order T from
    fun ρ => orderRen _ ρ]
  simp only [coords,coordAt,fiberRen]; rfl

theorem coordRen (S : Form [t]) (m : VN g) (ρ : Ren (n::g) h) :
    binary (coords S m) ρ = coordAt S (ρ (.s m)) (ρ .z) := by
  simp only [binary,coords,coordAt,fiberRen]; rfl

theorem compareRen (S : Form [t]) (T : Form [t,t]) (m j : VN g) (ρ : Ren g h) :
    binary (compareWords S T m j) ρ = compareWords S T (ρ m) (ρ j) := by
  have e : rev (index S T m) =
      ahead S T (.s .z) (.s (.s .z)) (.s (.s (.s m))) (.z : VN (n::word t::word t::g)) := by
    unfold rev
    rw [indexEq,aheadRen]; rfl
  have f : rev (index S T (ρ m)) =
      ahead S T (.s .z) (.s (.s .z)) (.s (.s (.s (ρ m)))) (.z : VN (n::word t::word t::h)) := by
    unfold rev
    rw [indexEq,aheadRen]; rfl
  unfold binary compareWords lex
  rw [e,f]
  simp only [words,Form.up,indexEq,Form.ren,raceRen,aheadRen,graphRen]
  rfl

theorem indexAt (S : Form [t]) (T : Form [t,t]) (m j : VN g) :
    predAt j (index S T m) = byLetter (coordAt S m j) (order T) := by
  let ρ : Ren (n::g) g := plug j
  have e : predAt j (index S T m) = binary (byLetter (coords S m) (order T)) ρ := by
    unfold predAt index indexed Form.atV binary
    rw [ren_ren]
    apply ren_ext
    intro k x
    cases x with
    | z => rfl
    | s x => cases x with
      | z => rfl
      | s x => cases x <;> rfl
  rw [e,letterRen,coordRen,orderRen]
  rfl

theorem turnIndex (S : Form [t]) (T : Form [t,t]) (m : VN g) :
    turn (index S T m) = byLetter (coords S m) (order T) := by
  unfold turn index indexed
  rw [ren_ren]
  apply Form.ident
  intro k x
  cases x with
  | z => rfl
  | s x => cases x with
    | z => rfl
    | s x => cases x <;> rfl

theorem indexSize (S : Form [t]) (T : Form [t,t]) (m : VN g) :
    sz (index S T m) ≤ scale S T + 10 := by
  rw [indexEq]; exact aheadSize _ _ _ _ _ _

theorem compareSize (S : Form [t]) (T : Form [t,t]) (m j : VN g) :
    sz (compareWords S T m j) ≤ scale S T + 39 := by
  have b : sz (words S m) ≤ limit S + 27 := graphSize _ _ _
  have c := indexSize S T m
  refine Nat.le_trans (lexSize _ _ _) ?_
  unfold scale at *; omega

structure OrderedOn (Γ : Hyps g) (S : Form [t]) (T : Form [t,t]) : Prop where
  trans : transitive (order T) ∈ Γ
  antisymm : anti (order T) ∈ Γ
  least : wo S T ∈ Γ

variable {S : Form [t]} {T : Form [t,t]}

theorem OrderedOn.up (o : OrderedOn Γ S T) (k : Lev) : OrderedOn (more k Γ) S T := by
  refine ⟨?_,antiUp k o.antisymm,?_⟩
  · have e := more_mem k o.trans
    unfold Form.up at e
    rw [transRen,show (order T).ren (lift t (lift t (wk k : Ren g (k::g)))) = order T from orderRen _ _] at e
    exact e
  · have e := more_mem k o.least
    unfold Form.up at e
    rwa [woRen] at e

theorem OrderedOn.add (o : OrderedOn Γ S T) (a : Form g) : OrderedOn (a::Γ) S T :=
  ⟨.tail _ o.trans,.tail _ o.antisymm,.tail _ o.least⟩

theorem OrderedOn.separate (o : OrderedOn Γ S T) (m : VN g) (w : scale S T+40 ≤ M) :
    RPrv M P (2*limit S + 100*typeSlot t+342) Γ (separates (words S m) (index S T m) m) := by
  let k := word t
  have e : rev (index S T m) =
      ahead S T (.s .z) (.s (.s .z)) (.s (.s (.s m))) (.z : VN (n::k::k::g)) := by
    unfold rev
    rw [indexEq,aheadRen]; rfl
  unfold separates
  rw [e,indexEq]
  unfold words Form.up
  rw [graphRen,graphRen]
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  apply RPrv.impI
  apply RPrv.impI
  exact graphEq (p:=.z) (q:=.s .z) (m:=.s (.s m)) w
    (.tail _ (.tail _ (.tail _ (.tail _ (antiUp k (antiUp k o.antisymm))))))
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.tail _ (.head _))

theorem coverage (S : Form [t]) (m i : VN g) :
    RPrv M P 6 Γ (covered (words S m) (coordAt S m i)) := by
  apply RPrv.allI
  apply RPrv.impI
  exact completeAt (.head _) (.s i)

theorem OrderedOn.imageMin (o : OrderedOn Γ S T) (m i : VN g) (F : Form (word t::g))
    (lo : high g ≤ typeSlot t) (w : max (scale S T) (sz F)+43 ≤ M) :
    RPrv M P 92 Γ (minimum (cutAt F (coordAt S m i)) (order T)) := by
  refine woMin _ _ _ lo ?_ o.least (imageAllowed _ _ _ _)
  have b := imageBound S m i F
  unfold scale limit at w
  unfold limit at b
  omega

#print axioms OrderedOn.separate
end FiniteTypes.Ordered.High
