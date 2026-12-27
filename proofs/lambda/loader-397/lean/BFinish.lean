-- maxilism | CC BY 4.0 for original contributions
import BMax
import BJoin
import BPlus
import BTests

/- The closed union of all presentations is a maximal deterministic
   order. `R` sees the predecessors, `N` tests the whole book for a next
   point. The transfer hypotheses are proofs in the restricted calculus. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
variable {g : Ctx} {k : Lev} {M P d : Nat} {Γ : Hyps g} {R N : Rule k}
variable {B U : V g (book k)} {c : V g k} {a : Form g}

theorem joinValid (f : Laws R N M P d) (w : cost R + 500 ≤ M) (j : joined R B ∈ Γ) :
    RPrv M P (d+80*cost R+12010) Γ (valid R B) := by
  have q : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine RPrv.have' (lin B) (Nat.le_trans (linSize _) (by omega)) ((joinLin f w j).mono (by omega)) ?_
  refine .andI (.hyp (.head _)) (.andI ?_ ?_)
  · exact (obeyJoin f w (.tail _ j) (.head _) (joinInit f w)).mono (by omega)
  · exact (joinTests w (.tail _ j) (joinInit f w)).mono (by omega)

theorem plusValid (f : Laws R N M P d) (w : cost R + 500 ≤ M) (v : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (h : (pt B c).neg ∈ Γ) (t : tick N B c ∈ Γ) :
    RPrv M P (d+40*cost R+6010) Γ (valid R U) := by
  have b : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  have l : typeSlot k ≤ cost R := Nat.le_max_left _ _
  refine RPrv.have' (lin B) (Nat.le_trans (linSize _) (by omega)) ((linOf v).mono (by omega)) ?_
  refine RPrv.have' (lin U) (Nat.le_trans (linSize _) (by omega))
    ((plusLin b (.head _) (.tail _ e) (.tail _ h)).mono (by omega)) ?_
  refine RPrv.have' (fullPast B U c) (Nat.le_trans (fullPastSize _ _ _) (by omega))
    ((plusPast b (.tail _ (.head _)) (by inn) (by inn)).mono (by omega)) ?_
  refine .andI (.hyp (.tail _ (.head _))) (.andI ?_ ?_)
  · exact (obeyPlus f w (by inn) (by inn) (.tail _ (.head _)) (.head _) (by inn)).mono (by omega)
  · exact (plusTests b (R:=R) (by inn) (by inn) (.head _)).mono (by omega)

/-- A new point, if licensed at the whole union, would put itself inside
    that union. No restriction on the size of the surrounding context. -/
theorem noFresh (f : Laws R N M P d) (w : cost R + 500 ≤ M) (j : joined R B ∈ Γ)
    (v : valid R B ∈ Γ) (h : (pt B c).neg ∈ Γ) (t : tick N B c ∈ Γ) :
    RPrv M P (d+40*cost R+6020) Γ a := by
  have b : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  have szE := extendSize (.s B) (.z : V (book k::g) (book k)) (.s c)
  refine RPrv.have' _ ?_ ((extendUnion w j h).mono (by omega)) (.exE (.head _) ?_)
  · simp only [sz,book,Ordered.cell,typeSlot]; omega
  have j' := more_mem (book k) j; have v' := more_mem (book k) v
  have h' := more_mem (book k) h; have t' := more_mem (book k) t
  simp only [Form.up,Form.ren,joinedRen,validRen,ptRen,tickRen] at j' v' h' t'
  refine RPrv.have' (valid R .z) (Nat.le_trans (validSize _ _) (by omega))
    ((plusValid f w (.tail _ (.tail _ v')) (.head _) (.tail _ (.tail _ h'))
      (.tail _ (.tail _ t'))).mono (by omega)) ?_
  exact (cannotExtend w (.tail _ (.tail _ (.tail _ j'))) (.tail _ (.tail _ (.tail _ h')))
    (.tail _ (.head _)) (.head _)).mono (by omega)

def closed (N : Rule k) (B : V g (book k)) :=
  Form.all k ((tick N (.s B) .z).imp (pt (.s B) .z))

theorem closedRen (N : Rule k) (B : V g (book k)) {h : Ctx} (ρ : Ren g h) :
    (closed N B).ren ρ = closed N (ρ B) := by
  simp only [closed,Ordered.allRen,Ordered.impRen,ptRen,tickRen]; rfl

theorem closedSize (N : Rule k) (B : V g (book k)) : sz (closed N B) ≤ cost N + 160 := by
  have a := tickSize N (.s B) .z; have b := ptSize (.s B) .z
  simp only [closed,sz_all,sz_imp,cost] at *; omega

theorem joinClosed (f : Laws R N M P d) (w : cost R + 500 ≤ M) (j : joined R B ∈ Γ)
    (v : valid R B ∈ Γ) : RPrv M P (d+40*cost R+6024) Γ (closed N B) := by
  refine .allI (.impI (.contra ?_ ?_))
  · have j' := more_mem k j; have v' := more_mem k v
    simp only [Form.up,joinedRen,validRen] at j' v'
    exact noFresh f w (.tail _ (.tail _ j')) (.tail _ (.tail _ v')) (.head _) (.tail _ (.head _))
  · have := ptSize (.s B) .z; unfold cost at w; omega

def solution (R N : Rule k) (B : V g (book k)) :=
  (joined R B).conj ((valid R B).conj (closed N B))

def solved (R N : Rule k) : Form g := .ex (book k) (solution R N .z)

theorem solvedSize (R N : Rule k) : sz (solved (g:=g) R N) ≤ max (cost R) (cost N)+170 := by
  have a := joinedSize R (.z : V (book k::g) (book k))
  have b := validSize R (.z : V (book k::g) (book k))
  have l := closedSize N (.z : V (book k::g) (book k))
  have h : typeSlot k ≤ cost R := Nat.le_max_left _ _
  simp only [solved,solution,sz,book,Ordered.cell,typeSlot]; omega

/-- At most one invocation of a rule law on a branch of the proof.
    The height is additive in the height of those laws. -/
theorem maximal (f : Laws R N M P d) (w : cost R + 500 ≤ M) :
    RPrv M P (d+80*cost R+12020) Γ (solved R N) := by
  have r := joinedSize R (.z : V (book k::g) (book k))
  have h : typeSlot k ≤ cost R := Nat.le_max_left _ _
  refine RPrv.have' _ ?_ ((joinExists R w).mono (by omega)) (.exE (.head _) ?_)
  · simp only [sz,book,Ordered.cell,typeSlot]; omega
  refine RPrv.have' (valid R .z) (Nat.le_trans (validSize _ _) (by omega))
    ((joinValid f w (.head _)).mono (by omega)) ?_
  refine .exHere (.andI (.hyp (.tail _ (.head _))) (.andI (.hyp (.head _)) ?_))
  exact (joinClosed f w (.tail _ (.head _)) (.head _)).mono (by omega)

theorem maximalTree (f : Laws R N M P d) (w : max (cost R) (cost N) + 500 ≤ M) :
    RTree (wid M) P (d+80*cost R+12020) [(solved (g:=[]) R N).neg] :=
  maximal f (by omega) ⟨by omega,Nat.zero_le _,by simp⟩ (Nat.le_trans (solvedSize R N) (by omega))

#print axioms joinValid
#print axioms plusValid
#print axioms noFresh
#print axioms maximalTree
end FiniteTypes.Birth
