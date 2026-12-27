-- maxilism | CC BY 4.0 for original contributions
import HighShort

/- Minimize the lengths realized in the given class of words. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}

theorem lengthMin (S : Form [t]) (F : Form (word t::g))
    (lo : high g ≤ 3) (w : max (limit S) (sz F) + 80 ≤ M) :
    RPrv M P 40 Γ (minimum ((anyWords S).conj F) (shorter S)) := by
  let B := (anyWords S).conj F
  let C := lengths S (.z : V (word t::g) (word t))
  have l : 7*typeSlot t + 100 ≤ limit S := Nat.le_max_right _ _
  have a : sz C ≤ limit S + 27 := lengthsSize _ _
  have b : sz B ≤ max (limit S) (sz F) + 41 := by
    have u := anyWordsSize (g:=g) S
    simp only [B,sz]; omega
  have h : sz (cutAt B C) + 15 ≤ M := by
    simp only [cutAt,line,sz,sz_ren,cell,typeSlot]; omega
  have r : sz (minimum (cutAt B C) natOrder) ≤ M := by
    refine Nat.le_trans (minBound _ _) ?_
    simp only [natOrder,leN,sz,typeSlot]; omega
  have c : sz (covered B C) ≤ M := by
    simp only [covered,sz_all,sz_imp,sz,cell,typeSlot]; omega
  refine RPrv.have' _ r ((natLeast _ lo h).mono (by decide)) ?_
  refine RPrv.have' _ c ?_ ?_
  · apply RPrv.allI
    apply RPrv.impI
    exact RPrv.andE (a:=anyWords S) (b:=F) (.head _) (.hyp (.head _))
  · refine (project B C natOrder (.head _) (.tail _ (.head _)) ?_).mono (by decide)
    simp only [cell,typeSlot]; omega

theorem shortTrans (S : Form [t]) (w : limit S + 40 ≤ M) :
    RPrv M P 40 Γ (transitive (shorter S)) := by
  have r : sz (transitive (natOrder (g:=g))) ≤ M := by
    simp only [transitive,across,natOrder,leN,sz_all,sz_imp,sz_up,sz_ren,sz,typeSlot]; omega
  refine RPrv.have' _ r (natTrans.mono (by decide)) ?_
  exact (letterTrans _ natOrder (.head _) (Nat.zero_le _)).mono (by decide)

#print axioms lengthMin
#print axioms shortTrans
end FiniteTypes.Ordered.High
