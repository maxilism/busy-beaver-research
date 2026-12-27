-- maxilism | CC BY 4.0 for original contributions
import BRead

/- The two collected graphs use closed membership and precedence
   formulas. Here we recover the extension law between the graphs.
   In particular no collection with the old graph free is needed. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
variable {g : Ctx} {k : Lev} {M P : Nat} {Γ : Hyps g} {R : Rule k}
variable {B U : V g (book k)} {c x y : V g k} {a b u e f z : Form g}

private theorem byOr (i : a.iffF b ∈ Γ) (j : u.iffF (b.or z) ∈ Γ) :
    RPrv M P 16 Γ (u.iffF (a.or z)) := by
  refine .iffI ?_ (.iff2 (.tail _ j) (.orE (.head _) ?_ ?_))
  · refine .andE (.tail _ j) (.impE (.head _) (.hyp (by inn)) (.orE (.head _) ?_ ?_))
    · exact .orL (.iff2 (by inn) (.hyp (.head _)))
    · exact .orR (.hyp (.head _))
  · exact .orL (.iff1 (.tail _ (.tail _ i)) (.hyp (.head _)))
  · exact .orR (.hyp (.head _))

private theorem byOrAnd (i : a.iffF b ∈ Γ) (l : e.iffF f ∈ Γ) (j : u.iffF (b.or (f.conj z)) ∈ Γ) :
    RPrv M P 18 Γ (u.iffF (a.or (e.conj z))) := by
  refine .iffI ?_ (.iff2 (.tail _ j) (.orE (.head _) ?_ ?_))
  · refine .andE (.tail _ j) (.impE (.head _) (.hyp (by inn)) (.orE (.head _) ?_ ?_))
    · exact .orL (.iff2 (by inn) (.hyp (.head _)))
    · refine .andE (.head _) (.orR (.andI ?_ (.hyp (.tail _ (.head _)))))
      exact .iff2 (by inn) (.hyp (.head _))
  · exact .orL (.iff1 (.tail _ (.tail _ i)) (.hyp (.head _)))
  · refine .andE (.head _) (.orR (.andI ?_ (.hyp (.tail _ (.head _)))))
    exact .iff1 (by inn) (.hyp (.head _))

private theorem ptLaw (w : cost R+500 ≤ M) (j : joined R B ∈ Γ) (a : added R c U ∈ Γ)
    (x : V g k) : RPrv M P 20 Γ ((pt U x).iffF (topPt B c x)) := by
  have s := ptSize B x; have t := memberSize R x; have h := extraSize R c x; have r := ptSize U x
  unfold cost at *
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((joinPt j x).mono (by decide)) ?_
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((addPt (.tail _ a) x).mono (by decide)) ?_
  exact (byOr (.tail _ (.head _)) (.head _)).mono (by decide)

private theorem edgeLaw (w : cost R+500 ≤ M) (j : joined R B ∈ Γ) (a : added R c U ∈ Γ)
    (x y : V g k) : RPrv M P 21 Γ ((lt U x y).iffF (topLt B c x y)) := by
  have s := ptSize B x; have t := memberSize R x; have h := extraLtSize R c x y; have r := ltSize U x y
  have e := edgeSize R x y; have l := ltSize B x y
  unfold cost at *
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((joinPt j x).mono (by decide)) ?_
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((joinLt (.tail _ j) x y).mono (by decide)) ?_
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((addLt (.tail _ (.tail _ a)) x y).mono (by decide)) ?_
  exact byOrAnd (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.head _)

theorem link (w : cost R+500 ≤ M) (j : joined R B ∈ Γ) (a : added R c U ∈ Γ) :
    RPrv M P 26 Γ (extend B U c) := by
  refine .andI (.allI ?_) (.allI (.allI ?_))
  · have j' := more_mem k j; have a' := more_mem k a
    rw [Form.up,joinedRen] at j'
    rw [Form.up,addedRen] at a'
    exact (ptLaw w j' a' .z).mono (by decide)
  · have j' := more_mem k (more_mem k j); have a' := more_mem k (more_mem k a)
    simp only [Form.up,joinedRen,addedRen] at j' a'
    exact edgeLaw w j' a' (.s .z) .z

theorem extLast (w : typeSlot k + 500 ≤ M) (e : extend B U c ∈ Γ) : RPrv M P 12 Γ (pt U c) := by
  have s := ptSize U c; have t := topPtSize B c c
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((extPt e c).mono (by decide)) ?_
  exact RPrv.iff2 (.head _) (.orR ((Ordered.High.eqRefl c).mono (by decide)))

#print axioms link
end FiniteTypes.Birth
