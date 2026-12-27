-- maxilism | CC BY 4.0 for original contributions
import BSize

/- Reading the order, tests and graph specifications of a book.
   Each lemma uses only elimination from the given hypotheses. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
open Ordered (allRen impRen)
variable {g : Ctx} {k : Lev} {R : Rule k} {B U : V g (book k)}
variable {x y z c : V g k} {M P : Nat} {Γ : Hyps g}

theorem linOf (a : valid R B ∈ Γ) : RPrv M P 5 Γ (lin B) :=
  .andE a (.hyp (.head _))

theorem obeyOf (a : valid R B ∈ Γ) : RPrv M P 5 Γ (obey R B) :=
  .andE a (.andE (.tail _ (.head _)) (.hyp (.head _)))

theorem cmpOf (a : valid R B ∈ Γ) : RPrv M P 5 Γ (compareTest B) :=
  .andE a (.andE (.tail _ (.head _)) (.andE (.tail _ (.head _)) (.hyp (.head _))))

theorem minOf (a : valid R B ∈ Γ) : RPrv M P 5 Γ (minTest B) :=
  .andE a (.andE (.tail _ (.head _)) (.andE (.tail _ (.head _)) (.hyp (.tail _ (.head _)))))

theorem endsOf (l : lin B ∈ Γ) (i : lt B x y ∈ Γ) :
    RPrv M P 15 Γ ((pt B x).conj (pt B y)) := by
  unfold lin ends at l
  refine RPrv.andE l (RPrv.allE (.head _) x ?_)
  simp only [Form.atV,allRen]
  refine RPrv.allE (.head _) y ?_
  simp only [Form.atV,impRen,Form.ren,ltRen,ptRen]
  exact RPrv.mp (.head _) (.hyp (.tail _ (.tail _ (.tail _ (.tail _ i)))))

theorem chainOf (l : lin B ∈ Γ) (i : lt B x y ∈ Γ) (j : lt B y z ∈ Γ) :
    RPrv M P 15 Γ (lt B x z) := by
  unfold lin chain at l
  refine RPrv.andE l (RPrv.andE (.tail _ (.head _)) (RPrv.allE (.head _) x ?_))
  simp only [Form.atV,allRen]
  refine RPrv.allE (.head _) y ?_
  simp only [Form.atV,allRen]
  refine RPrv.allE (.head _) z ?_
  simp only [Form.atV,impRen,ltRen]
  refine RPrv.impE (.head _) (.hyp ?_) (RPrv.mp (.head _) (.hyp ?_))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ j)))))))

theorem triOf (l : lin B ∈ Γ) (i : pt B x ∈ Γ) (j : pt B y ∈ Γ) :
    RPrv M P 15 Γ (tri B x y) := by
  unfold lin total at l
  refine RPrv.andE l (RPrv.andE (.tail _ (.head _)) (RPrv.allE (.tail _ (.head _)) x ?_))
  simp only [Form.atV,allRen]
  refine RPrv.allE (.head _) y ?_
  simp only [Form.atV,impRen,ptRen,triRen]
  refine RPrv.impE (.head _) (.hyp ?_) (RPrv.mp (.head _) (.hyp ?_))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ j))))))

theorem tickOf (l : obey R B ∈ Γ) (i : pt B x ∈ Γ) : RPrv M P 5 Γ (tick R B x) := by
  unfold obey at l
  refine RPrv.allE l x ?_
  simp only [Form.atV,impRen,ptRen,tickRen]
  exact RPrv.mp (.head _) (.hyp (.tail _ i))

theorem colsAt (a : cols B U x y ∈ Γ) (z : V g k) :
    RPrv M P 5 Γ ((lt B z x).iffF (lt U z y)) := by
  unfold cols at a
  refine RPrv.allE a z ?_
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ltRen]
  exact RPrv.hyp (.head _)

theorem pastAt (a : past B U x ∈ Γ) (e : lt B z x ∈ Γ) : RPrv M P 5 Γ (agree B U z) := by
  unfold past at a
  refine RPrv.allE a z ?_
  simp only [Form.atV,impRen,ltRen,agreeRen]
  exact RPrv.mp (.head _) (.hyp (.tail _ e))

theorem initAt (a : Birth.initial B U ∈ Γ) (i : pt B x ∈ Γ) : RPrv M P 5 Γ (agree B U x) := by
  unfold Birth.initial at a
  refine RPrv.allE a x ?_
  simp only [Form.atV,impRen,ptRen,agreeRen]
  exact RPrv.mp (.head _) (.hyp (.tail _ i))

theorem joinPt (a : joined R U ∈ Γ) (x : V g k) :
    RPrv M P 8 Γ ((pt U x).iffF (member R x)) := by
  unfold joined at a
  refine RPrv.andE a (RPrv.allE (.head _) x ?_)
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ptRen,memberRen]
  exact RPrv.hyp (.head _)

theorem joinLt (a : joined R U ∈ Γ) (x y : V g k) :
    RPrv M P 8 Γ ((lt U x y).iffF (edge R x y)) := by
  unfold joined at a
  refine RPrv.andE a (RPrv.allE (.tail _ (.head _)) x ?_)
  simp only [Form.atV,allRen]
  refine RPrv.allE (.head _) y ?_
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ltRen,edgeRen]
  exact RPrv.hyp (.head _)

theorem addPt (a : added R c U ∈ Γ) (x : V g k) :
    RPrv M P 8 Γ ((pt U x).iffF (extra R c x)) := by
  unfold added at a
  refine RPrv.andE a (RPrv.allE (.head _) x ?_)
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ptRen,extraRen]
  exact RPrv.hyp (.head _)

theorem addLt (a : added R c U ∈ Γ) (x y : V g k) :
    RPrv M P 8 Γ ((lt U x y).iffF (extraLt R c x y)) := by
  unfold added at a
  refine RPrv.andE a (RPrv.allE (.tail _ (.head _)) x ?_)
  simp only [Form.atV,allRen]
  refine RPrv.allE (.head _) y ?_
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ltRen,extraLtRen]
  exact RPrv.hyp (.head _)

theorem extPt (a : extend B U c ∈ Γ) (x : V g k) :
    RPrv M P 8 Γ ((pt U x).iffF (topPt B c x)) := by
  unfold extend at a
  refine RPrv.andE a (RPrv.allE (.head _) x ?_)
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ptRen,topPtRen]
  exact RPrv.hyp (.head _)

theorem extLt (a : extend B U c ∈ Γ) (x y : V g k) :
    RPrv M P 8 Γ ((lt U x y).iffF (topLt B c x y)) := by
  unfold extend at a
  refine RPrv.andE a (RPrv.allE (.tail _ (.head _)) x ?_)
  simp only [Form.atV,allRen]
  refine RPrv.allE (.head _) y ?_
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ltRen,topLtRen]
  exact RPrv.hyp (.head _)

#print axioms chainOf
#print axioms tickOf
#print axioms initAt
#print axioms joinLt
#print axioms addLt
#print axioms extLt
end FiniteTypes.Birth
