-- maxilism | CC BY 4.0 for original contributions
import BObey
import BCode

/- A valid proper extension is impossible: its new point would already
   have been in the closed union. This implication does not use linearity,
   minimum tests, or any laws for the rule itself. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
variable {g h : Ctx} {k : Lev} {M P d : Nat} {Γ : Hyps g} {R N : Rule k}
variable {B U : V g (book k)} {x c : V g k} {a : Form g}

/-- Any point of a valid book belongs to the union, even without
    comparison. In particular an extension ought to have no new point. -/
theorem included (j : joined R B ∈ Γ) (v : valid R U ∈ Γ) (p : pt U c ∈ Γ) :
    RPrv M P 10 Γ (pt B c) := by
  refine .andE j (.allE (.head _) c ?_)
  simp only [Form.atV,Form.iffF,Form.ren,Ordered.impRen,ptRen,memberRen]
  refine .iff2 (.head _) (.exI U ?_)
  simp only [Form.atV,Form.ren,validRen,ptRen]
  exact .andI (.hyp (by inn)) (.hyp (by inn))

theorem freshMember (j : joined R B ∈ Γ) (h : (pt B c).neg ∈ Γ) :
    RPrv M P 10 Γ (member R c).neg := by
  refine .negI (.exE (.head _) (.andE (.head _) ?_))
  have p := more_mem (book k) h
  rw [Form.up,Form.ren,ptRen] at p
  have q := more_mem (book k) j
  rw [Form.up,joinedRen] at q
  refine RPrv.negE (a:=pt (.s B) (.s c)) (by exact .tail _ (.tail _ (.tail _ (.tail _ p)))) ?_
  refine RPrv.andE (a:=.all k ((pt (.s (.s B)) .z).iffF (member R .z)))
    (b:=.all k (.all k ((lt (.s (.s (.s B))) (.s .z) .z).iffF (edge R (.s .z) .z))))
    (.tail _ (.tail _ (.tail _ (.tail _ q)))) (RPrv.allE (.head _) (.s c) ?_)
  simp only [Form.atV,Form.iffF,Form.ren,Ordered.impRen,ptRen,memberRen]
  refine .iff2 (.head _) (.exI .z ?_)
  simp only [Form.atV,Form.ren,validRen,ptRen]
  exact .andI (.hyp (by inn)) (.hyp (by inn))

theorem cannotExtend (w : cost R + 500 ≤ M) (j : joined R B ∈ Γ) (h : (pt B c).neg ∈ Γ)
    (e : extend B U c ∈ Γ) (v : valid R U ∈ Γ) : RPrv M P 13 Γ a := by
  have t : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine RPrv.have' (pt U c) (Nat.le_trans (ptSize _ _) (by omega)) (extLast t e) ?_
  exact RPrv.negE (.tail _ h) ((included (.tail _ j) (.tail _ v) (.head _)).mono (by decide))

/-- Produce a one-point extension of any presentation of the closed
    union. The existence proof behind `addExists` uses no free B. -/
theorem extendUnion (w : cost R + 500 ≤ M) (j : joined R B ∈ Γ) (h : (pt B c).neg ∈ Γ) :
    RPrv M P (40*cost R+6005) Γ (.ex (book k) (extend (.s B) .z (.s c))) := by
  have b := memberSize R c
  have q := addedSize R (.s c) (.z : V (book k::g) (book k))
  have l : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine RPrv.have' (member R c).neg (by rw [sz]; omega) ((freshMember j h).mono (by omega)) ?_
  refine RPrv.have' _ ?_ ((addExists R c w (.head _)).mono (by omega)) (.exE (.head _) ?_)
  · simp only [sz,book,Ordered.cell,typeSlot]; omega
  have j' := more_mem (book k) j
  rw [Form.up,joinedRen] at j'
  exact .exHere ((link w (.tail _ (.tail _ (.tail _ j'))) (.head _)).mono (by omega))

#print axioms cannotExtend
#print axioms extendUnion
end FiniteTypes.Birth
