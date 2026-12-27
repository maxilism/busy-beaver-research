-- maxilism | CC BY 4.0 for original contributions
import HighGraph
import HighCell

set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {p q : V g (word t)} {m l i : VN g} {v y : V g t} {z : V g (cell t)}

theorem keyBound (w : limit S + 40 ≤ M) (a : graph S p m ∈ Γ) (b : Form.mem p z ∈ Γ)
    (c : code z i v ∈ Γ) : RPrv M P (100*typeSlot t+320) Γ (ltN i m) := by
  have r : 7*typeSlot t+100 ≤ M := by unfold limit at w; omega
  refine RPrv.have' _ (Nat.le_trans (locatedSize S z m) (by omega))
    ((locate a b).mono (by omega)) ?_
  unfold located
  refine RPrv.exE (.head _) (RPrv.andE (.head _) ?_)
  refine RPrv.exE (.tail _ (.head _)) (RPrv.andE (.head _) ?_)
  refine RPrv.have' (eqF (.s (.s i)) (.s .z)) (Nat.zero_le _) ?_ ?_
  · refine (codeKey (v:=.s (.s v)) r ?_ (.tail _ (.head _))).mono (by omega)
    exact .tail _ (.tail _ (.tail _ (codeUp t (.tail _ (.tail _ (.tail _ (codeUp n (.tail _ c))))))))
  · apply RPrv.arith
    intro u h
    have e : u (.s (.s i)) = u (.s .z) := h _ (.head _)
    have f : u (.s .z) < u (.s (.s m)) := h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    change u (.s (.s i)) < u (.s (.s m))
    omega

theorem readFrom (a : Form.mem p z ∈ Γ) (b : code z i v ∈ Γ) (c : allowed S v ∈ Γ) :
    RPrv M P 5 Γ (readAt S p m i v) := by
  unfold readAt present
  refine RPrv.andI (.hyp c) (RPrv.orR (RPrv.exI z ?_))
  simp only [Form.atV,Form.ren,codeRen]
  exact RPrv.andI (.hyp a) (.hyp b)

theorem readCell (w : 7*typeSlot t+100 ≤ M) (a : readAt S q m i v ∈ Γ)
    (b : code z i v ∈ Γ) (c : ltN i m ∈ Γ) :
    RPrv M P (100*typeSlot t+306) Γ (Form.mem q z) := by
  unfold readAt present at a
  refine RPrv.andE a (RPrv.orE (.tail _ (.head _)) ?_ ?_)
  · exact .arithF fun _ h => Nat.not_lt_of_le (h _ (.head _))
      (h _ (.tail _ (.tail _ (.tail _ c))))
  refine RPrv.exE (.head _) (RPrv.andE (.head _) ?_)
  refine RPrv.have' (same .z (.s z)) ?_ ?_ ?_
  · rw [sz_same]; simp only [typeSlot]; omega
  · exact codeUnique w (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
      (codeUp (cell t) (.tail _ (.tail _ (.tail _ b)))))))
  · exact RPrv.extI (.s q) (.head _) (.tail _ (.head _))

#print axioms keyBound
end FiniteTypes.Ordered.High
