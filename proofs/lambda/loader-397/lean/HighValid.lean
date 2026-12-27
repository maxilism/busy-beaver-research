-- maxilism | CC BY 4.0 for original contributions
import HighPreserve

set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}
variable {S : Form [t]} {p q : V g (word t)} {m l : VN g} {y : V g t} {z : V g (cell t)}

theorem keepLocation (s : succF m l ∈ Γ) (h : located S z m ∈ Γ) :
    RPrv M P 4 Γ (located S z l) := by
  unfold located at h ⊢
  refine RPrv.exE h (RPrv.exHere (RPrv.andE (.head _) (RPrv.andI ?_ (.hyp (.tail _ (.head _))))))
  apply RPrv.arith
  intro r a
  have b : r .z < r (.s m) := a _ (.head _)
  have c : r (.s l) = r (.s m)+1 := a _ (.tail _ (.tail _ (.tail _ (more_mem n s))))
  omega

theorem newLocation (s : succF m l ∈ Γ) (h : code z m y ∈ Γ) (e : allowed S y ∈ Γ) :
    RPrv M P 4 Γ (located S z l) := by
  refine RPrv.exI m ?_
  simp only [Form.atV,Form.ren,ltN,allowedRen,codeRen]
  refine RPrv.andI ?_ (RPrv.exI y ?_)
  · apply RPrv.arith
    intro r a
    have b : r l = r m + 1 := a _ s
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) b.symm
  · simp only [Form.atV,Form.ren,allowedRen,codeRen]
    exact RPrv.andI (.hyp e) (.hyp h)

theorem Insert.locatedAt (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M)
    (b : Form.mem q z ∈ Γ) : RPrv M P 9 Γ (located S z l) := by
  have h : sz ((Form.mem p z).or (code z m y)) ≤ M := by
    have k := codeSize z m y
    simp only [sz_or,sz,cell,typeSlot]; unfold limit at w; omega
  refine RPrv.have' _ h ((plusGet a.grow b).mono (by decide)) (RPrv.orE (.head _) ?_ ?_)
  · refine RPrv.have' _ (Nat.le_trans (locatedSize S z m) (by omega))
      (locate (.tail _ (.tail _ a.old)) (.head _)) ?_
    exact (keepLocation (.tail _ (.tail _ (.tail _ a.succ))) (.head _)).mono (by decide)
  · exact (newLocation (.tail _ (.tail _ a.succ)) (.head _)
      (.tail _ (.tail _ a.letter))).mono (by decide)

theorem Insert.sound (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M) :
    RPrv M P 13 Γ (sound S q l) := by
  apply RPrv.allI
  apply RPrv.impI
  exact ((a.up (cell t)).add _).locatedAt w (.head _)

theorem Insert.valid (a : Insert Γ S p q m l y) (w : limit S + 40 ≤ M) :
    RPrv M P (100*typeSlot t+502) Γ (graph S q l) :=
  RPrv.andI ((a.covered w).mono (by omega))
    (RPrv.andI (a.functional w) ((a.sound w).mono (by omega)))

#print axioms Insert.valid
end FiniteTypes.Ordered.High
