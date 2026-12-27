-- maxilism | CC BY 4.0 for original contributions
import BRead
import HighCollect

/- The closed union gives an ordered alphabet. Its order is non-strict
   only on the field: outside the field even the diagonal is false.
   No witness of inhabitation is required. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
open Ordered (transitive minimum allRen impRen binary exchange)
open Ordered.High (order anti wo allowed eqMove eqSymm eqRefl)
variable {g h : Ctx} {k : Lev} {R : Rule k} {B : V g (book k)}
variable {x y z : V g k} {M P : Nat} {Γ : Hyps g}

def alphabet (R : Rule k) : Form [k] := member R .z

def labelLe (R : Rule k) (x y : V g k) := (edge R x y).or ((Eqv x y).conj (member R y))

/-- The older argument (index 1) is the proposed minimum. -/
def ordering (R : Rule k) : Form [k,k] := labelLe R (.s .z) .z

theorem labelLeRen (R : Rule k) (x y : V g k) (ρ : Ren g h) :
    (labelLe R x y).ren ρ = labelLe R (ρ x) (ρ y) := by
  simp only [labelLe,Form.or,Form.ren,edgeRen,Eqv_ren,memberRen]

theorem alphabetAt (R : Rule k) (x : V g k) : allowed (alphabet R) x = member R x := by
  rw [allowed,alphabet,memberRen]; rfl

theorem orderingHere (R : Rule k) :
    order (g:=g) (ordering R) = labelLe R (.s .z) .z := by
  rw [order,binary,ordering,labelLeRen]; rfl

theorem orderingAt (R : Rule k) (ρ : Ren h g) (x y : V g k) :
    (order (ordering R)).ren (put (put ρ x) y) = labelLe R x y := by
  rw [orderingHere,labelLeRen]; rfl

theorem alphabetSize (R : Rule k) : sz (alphabet R) ≤ cost R + 150 := memberSize R _

theorem labelLeSize (R : Rule k) (x y : V g k) : sz (labelLe R x y) ≤ cost R + 160 := by
  have e := edgeSize R x y; have b := memberSize R y; have f := sz_Eqv x y
  have : typeSlot k ≤ cost R := Nat.le_max_left _ _
  rw [labelLe,sz_or,sz]; omega

theorem orderingSize (R : Rule k) : sz (ordering R) ≤ cost R + 160 := labelLeSize R _ _

theorem joinOrderSize (R : Rule k) :
    sz ((transitive (g:=g) (order (ordering R))).conj
      ((anti (order (ordering R))).conj (wo (alphabet R) (ordering R)))) ≤ cost R + 200 := by
  have a := alphabetSize R; have b := orderingSize R
  have u := Ordered.High.transSize (order (g:=g) (ordering R))
  have v := Ordered.High.antiSize (order (g:=g) (ordering R))
  have r := Ordered.High.woSize (g:=g) (alphabet R) (ordering R)
  have : typeSlot k ≤ cost R := Nat.le_max_left _ _
  rw [show sz (order (g:=g) (ordering R)) = sz (ordering R) from sz_ren _ _] at u v
  simp only [sz]; omega

private structure Reads (R : Rule k) (B : V g (book k)) (M : Nat) (Γ : Hyps g) : Prop where
  width : cost R + 500 ≤ M
  spec : joined R B ∈ Γ
  line : lin B ∈ Γ
  least : minTest B ∈ Γ

private theorem Reads.add (a : Reads R B M Γ) (f : Form g) : Reads R B M (f::Γ) :=
  ⟨a.width,.tail _ a.spec,.tail _ a.line,.tail _ a.least⟩

private theorem Reads.up (a : Reads R B M Γ) (i : Lev) : Reads R (.s B) M (more i Γ) := by
  have j := more_mem i a.spec; have l := more_mem i a.line; have m := more_mem i a.least
  rw [Form.up,joinedRen] at j
  rw [Form.up,linRen] at l
  rw [Form.up,minTestRen] at m
  exact ⟨a.width,j,l,m⟩

private theorem Reads.slot (a : Reads R B M Γ) : typeSlot k + 500 ≤ M := by
  have w := a.width; unfold cost at w; omega

private theorem Reads.getPt (a : Reads R B M Γ) (p : member R x ∈ Γ) : RPrv M P 9 Γ (pt B x) := by
  refine RPrv.have' _ ?_ (joinPt a.spec x) (RPrv.iff2 (.head _) (.hyp (.tail _ p)))
  have := a.width; have := a.slot; have := ptSize B x; have := memberSize R x
  rw [sz_iff]; omega

private theorem Reads.putPt (a : Reads R B M Γ) (p : pt B x ∈ Γ) : RPrv M P 9 Γ (member R x) := by
  refine RPrv.have' _ ?_ (joinPt a.spec x) (RPrv.iff1 (.head _) (.hyp (.tail _ p)))
  have := a.width; have := a.slot; have := ptSize B x; have := memberSize R x
  rw [sz_iff]; omega

private theorem Reads.getLt (a : Reads R B M Γ) (p : edge R x y ∈ Γ) :
    RPrv M P 9 Γ (lt B x y) := by
  refine RPrv.have' _ ?_ (joinLt a.spec x y) (RPrv.iff2 (.head _) (.hyp (.tail _ p)))
  have := a.width; have := a.slot; have := ltSize B x y; have := edgeSize R x y
  rw [sz_iff]; omega

private theorem Reads.putLt (a : Reads R B M Γ) (p : RPrv M P 15 Γ (lt B x y)) :
    RPrv M P 18 Γ (edge R x y) := by
  refine RPrv.have' _ ?_ ((joinLt a.spec x y).mono (by decide))
    (RPrv.iff1 (.head _) (p.thin fun _ i => .tail _ i))
  have := a.width; have := a.slot; have := ltSize B x y; have := edgeSize R x y
  rw [sz_iff]; omega

private theorem Reads.compose (a : Reads R B M Γ) (e : edge R x y ∈ Γ) (f : edge R y z ∈ Γ) :
    RPrv M P 20 Γ (edge R x z) := by
  have w := a.slot
  refine RPrv.have' _ (Nat.le_trans (ltSize B x y) (by omega)) ((a.getLt e).mono (by decide)) ?_
  refine RPrv.have' _ (Nat.le_trans (ltSize B y z) (by omega))
    (((a.add _).getLt (.tail _ f)).mono (by decide)) ?_
  exact ((a.add _).add _).putLt (chainOf (.tail _ (.tail _ a.line)) (.tail _ (.head _)) (.head _))

private theorem Reads.step (a : Reads R B M Γ) (e : labelLe R x y ∈ Γ) (f : labelLe R y z ∈ Γ) :
    RPrv M P (2*cost R+400) Γ (labelLe R x z) := by
  have w := a.slot
  refine RPrv.orE e (RPrv.orE (.tail _ f) (RPrv.orL ?_) (RPrv.andE (.head _) (RPrv.orL ?_)))
    (RPrv.andE (.head _) ?_)
  · exact ((((a.add _).add _).compose (.tail _ (.head _)) (.head _))).mono (by omega)
  · let A := edge R (.s x) (.z : V (k::g) k)
    have h (v : V g k) : A.atV v = edge R x v := by simp only [A,Form.atV,edgeRen]; rfl
    have := dep_sz A; have : sz A ≤ cost R + 150 := edgeSize _ _ _
    rw [← h z]
    refine (eqMove A (x:=y) (by omega) (.head _) ?_).mono (by omega)
    rw [h]; exact .tail _ (.tail _ (.tail _ (.head _)))
  · let A := labelLe R (.z : V (k::g) k) (.s z)
    have h (v : V g k) : A.atV v = labelLe R v z := by simp only [A,Form.atV,labelLeRen]; rfl
    have := dep_sz A; have : sz A ≤ cost R + 160 := labelLeSize _ _ _
    refine RPrv.have' _ (Nat.le_trans (sz_Eqv y x) (by omega)) ((eqSymm (.head _)).mono (by omega)) ?_
    rw [← h x]
    refine (eqMove A (x:=y) (by omega) (.head _) ?_).mono (by omega)
    rw [h]; exact .tail _ (.tail _ (.tail _ (.tail _ f)))

private theorem Reads.tie (a : Reads R B M Γ) (e : labelLe R x y ∈ Γ) (f : labelLe R y x ∈ Γ) :
    RPrv M P 30 Γ (Eqv y x) := by
  have w := a.slot; have u := a.width
  refine RPrv.orE e (RPrv.orE (.tail _ f) ?_ (RPrv.andE (.head _) (.hyp (.head _))))
    (RPrv.andE (.head _) ?_)
  · refine RPrv.have' _ (Nat.le_trans (edgeSize R x x) (by omega))
      ((((a.add _).add _).compose (.tail _ (.head _)) (.head _)).mono (by decide)) ?_
    refine RPrv.have' _ (Nat.le_trans (ltSize B x x) (by omega))
      (((((a.add _).add _).add _).getLt (.head _)).mono (by decide)) ?_
    exact RPrv.andE (.head _) (RPrv.negE (.tail _ (.head _)) ((eqRefl x).mono (by decide)))
  · exact (eqSymm (.head _)).mono (by decide)

private theorem Reads.transitive (a : Reads R B M Γ) :
    RPrv M P (2*cost R+410) Γ (transitive (order (ordering R))) := by
  refine RPrv.allI (RPrv.allI (RPrv.allI ?_))
  rw [Ordered.acrossEq]
  simp only [orderingAt]
  refine RPrv.impI (RPrv.impI ?_)
  exact (((((a.up k).up k).up k).add _).add _).step (.tail _ (.head _)) (.head _)

private theorem Reads.anti (a : Reads R B M Γ) :
    RPrv M P 37 Γ (anti (order (ordering R))) := by
  refine RPrv.allI (RPrv.allI ?_)
  rw [orderingHere,labelLeRen]
  refine RPrv.impI (RPrv.andE (.head _) ?_)
  exact (((((a.up k).up k).add _).add _).add _).tie (.head _) (.tail _ (.head _))

variable {S : V g (pwr k)}

private theorem Reads.beats (a : Reads R B M Γ) (f : Birth.first B S x ∈ Γ)
    (m : member R y ∈ Γ) (b : Form.mem S y ∈ Γ) : RPrv M P 40 Γ (labelLe R x y) := by
  have w := a.slot
  refine RPrv.have' _ (Nat.le_trans (ptSize B y) (by omega)) ((a.getPt m).mono (by decide)) ?_
  refine RPrv.andE (.tail _ f) (RPrv.andE (.head _) ?_)
  refine RPrv.have' _ (Nat.le_trans (triSize B x y) (by omega)) ?_ ?_
  · exact (triOf (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ a.line))))) (.head _)
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).mono (by decide)
  refine RPrv.orE (.head _) (RPrv.orL ?_) (RPrv.orE (.head _)
    (RPrv.orR (RPrv.andI (.hyp (.head _)) (.hyp ?_))) ?_)
  · exact ((((((((a.add _).add _).add _).add _).add _).add _).add _).putLt (.hyp (.head _))).mono (by decide)
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ m)))))))
  · refine RPrv.allE (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) y ?_
    simp only [Form.atV,impRen,ltRen,Form.ren]
    refine RPrv.impE (.head _) (.hyp (.tail _ (.head _))) (RPrv.negE (.head _) (.hyp ?_))
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b)))))))))

private theorem Reads.winner (a : Reads R B M Γ) (f : Birth.first B S x ∈ Γ) :
    RPrv M P 46 Γ (((member R x).conj (.mem S x)).conj
      (.all k (((member R .z).conj (.mem (.s S) .z)).imp (labelLe R (.s x) .z)))) := by
  refine RPrv.andI ?_ (RPrv.allI (RPrv.impI (RPrv.andE (.head _) ?_)))
  · refine RPrv.andE f (RPrv.andE (.head _) (RPrv.andI ?_ (.hyp (.tail _ (.head _)))))
    exact (((((a.add _).add _).add _).add _).putPt (.head _)).mono (by decide)
  · have h := more_mem k f
    rw [Form.up,firstRen] at h
    exact ((((a.up k).add _).add _).add _).beats (.tail _ (.tail _ (.tail _ h))) (.head _) (.tail _ (.head _))

private theorem Reads.wo (a : Reads R B M Γ) :
    RPrv M P 60 Γ (wo (alphabet R) (ordering R)) := by
  refine RPrv.allI ?_
  unfold minimum Ordered.first
  simp only [alphabetAt,orderingHere,Form.ren,memberRen]
  let u := a.up (pwr k)
  refine RPrv.impI (RPrv.allE (.tail _ u.least) (.z : V (pwr k::g) (pwr k)) ?_)
  simp only [Form.atV,impRen,Form.ren,hitRen,firstRen]
  refine RPrv.impE (.head _) ?_ ?_
  · refine RPrv.exE (.tail _ (.head _)) (RPrv.exHere (RPrv.andE (.head _) ?_))
    refine RPrv.andI ?_ (.hyp (.tail _ (.head _)))
    exact (((((((u.add _).add _).up k).add _).add _).add _).getPt (.head _)).mono (by decide)
  · refine RPrv.exE (.head _) (RPrv.exHere ?_)
    exact ((((((u.add _).add _).add _).up k).add _).winner (.head _)).mono (by decide)

/-- The two order laws and the existence of minima for all ambient sets.
    The hypotheses permit an empty union, so this does not assert `High.good`. -/
theorem joinOrder (w : cost R + 500 ≤ M) (j : joined R B ∈ Γ) (a : valid R B ∈ Γ) :
    RPrv M P (40*cost R+6000) Γ ((transitive (order (ordering R))).conj
      ((anti (order (ordering R))).conj (wo (alphabet R) (ordering R)))) := by
  have u : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine RPrv.have' _ (Nat.le_trans (linSize B) (by omega)) ((linOf a).mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans (minTestSize B) (by omega)) ((minOf (.tail _ a)).mono (by omega)) ?_
  have t : Reads R B M (minTest B::lin B::Γ) := ⟨w,.tail _ (.tail _ j),.tail _ (.head _),.head _⟩
  exact RPrv.andI (t.transitive.mono (by omega)) (RPrv.andI (t.anti.mono (by omega)) (t.wo.mono (by omega)))

#print axioms joinOrder
#print axioms joinOrderSize
end FiniteTypes.Birth
