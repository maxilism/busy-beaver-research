-- maxilism | CC BY 4.0 for original contributions
import HighEq
import HighKey

/- Raising an arbitrary letter through singleton types uses only that
   letter as a free parameter. Adapted from the embedding argument
   in Code.lean and the restricted numerical key proof. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t k : Lev} {M P : Nat} {Γ : Hyps g}

theorem raiseSlot (u : Le t k) : typeSlot t ≤ typeSlot k := by
  induction u with
  | refl => exact Nat.le_refl _
  | up _ ih => exact Nat.le.step ih

theorem raiseLow (u : Le t k) (x : V g t) :
    Low (typeSlot k) (Emb u (.z : V (k::g) k) (.s x)) := by
  refine ⟨[t], Emb u .z (.s .z), put (fun {_} (v : V [] _) => nomatch v) x, ?_, ?_⟩
  · simpa only [high,Nat.max_zero] using raiseSlot u
  · rw [Emb_ren]; rfl

theorem raiseExists (u : Le t k) (x : V g t) (w : 7*typeSlot k ≤ M) :
    RPrv M P 6 Γ (.ex k (Emb u .z (.s x))) := by
  cases u with
  | refl =>
    refine RPrv.exI x ?_
    rw [Emb_atV,Emb_refl]
    exact eqRefl x
  | @up j u =>
    have a := sz_Emb u (.z : V (j::g) j) (.s x)
    refine RPrv.collectI _ (raiseLow u x) (by simp only [typeSlot] at w; omega)
      (RPrv.exHere ?_)
    unfold setDef
    rw [Emb_step,Emb_ren]
    exact .hyp (.head _)

private theorem fromBody {p q : V g (pwr k)} {A : Form (k::g)}
    (a : IsSet p A ∈ Γ) (b : IsSet q A ∈ Γ) : RPrv M P 13 Γ (Eqv p q) := by
  have r := more_mem k a
  have s := more_mem k b
  rw [IsSet_up] at r s
  apply RPrv.allI
  apply RPrv.iffI
  · exact RPrv.setI (.tail _ s) .z (RPrv.setE (.tail _ r) .z (.hyp (.head _)))
  · exact RPrv.setI (.tail _ r) .z (RPrv.setE (.tail _ s) .z (.hyp (.head _)))

theorem raiseUnique (u : Le t k) {p q : V g k} {x : V g t}
    (a : Emb u p x ∈ Γ) (b : Emb u q x ∈ Γ) : RPrv M P 13 Γ (Eqv p q) := by
  cases u with
  | refl =>
    rw [Emb_refl] at a b
    cases t with
    | n => exact RPrv.arith fun _ h => Eq.trans (h _ a) (Eq.symm (h _ b))
    | pwr j => exact fromBody (A:=.mem (.s x) .z) a b
  | up u =>
    rw [Emb_step] at a b
    exact fromBody a b

theorem raiseInj (u : Le t k) (w : 7*typeSlot k ≤ M) {p : V g k} {x y : V g t}
    (a : Emb u p x ∈ Γ) (b : Emb u p y ∈ Γ) : RPrv M P (4*typeSlot k) Γ (Eqv x y) := by
  induction u generalizing g with
  | refl =>
    rw [Emb_refl] at a b
    cases t with
    | n => exact RPrv.arith fun _ h => Eq.trans (Eq.symm (h _ a)) (h _ b)
    | pwr j =>
      have l := typeSlot_pos j
      have s := sz_Eqv x p
      simp only [typeSlot] at s w ⊢
      refine (RPrv.have' (d:=13) (Eqv x p) (by omega) ((eqSymm a).mono (by decide))
        (eqTrans (.head _) (.tail _ b))).mono (by omega)
  | @up j u ih =>
    have l := typeSlot_pos j
    have s := sz_Emb u (.z : V (j::g) j) (.s x)
    have r := sz_Emb u (.z : V (j::g) j) (.s y)
    simp only [typeSlot,Nat.mul_add,Nat.mul_one] at w ⊢
    refine RPrv.have' (.ex j (Emb u .z (.s x))) (by simp only [sz]; omega)
      ((raiseExists u x (by omega)).mono (by omega)) (RPrv.exE (.head _) ?_)
    have c := more_mem j a
    have e := more_mem j b
    rw [Emb_step,IsSet_up,Emb_ren] at c e
    refine RPrv.have' (.mem (.s p) .z) (by simp only [sz]; omega) ?_ ?_
    · refine (RPrv.setI (d:=0) (.tail _ (.tail _ c)) .z ?_).mono (by omega)
      rw [Emb_atV]
      exact .hyp (.head _)
    refine RPrv.have' (Emb u .z (.s y)) (by omega) ?_ ?_
    · have h := RPrv.setE (M:=M) (P:=P) (d:=0)
        (.tail (Form.mem (.s p) .z) (.tail (Emb u .z (.s x))
          (.tail (Form.up j (.ex j (Emb u .z (.s x)))) e))) .z (.hyp (.head _))
      rw [Emb_atV] at h
      exact h.mono (by omega)
    · rw [Eqv_up]
      exact ih (by omega) (.tail _ (.tail _ (.head _))) (.head _)

#print axioms raiseExists
#print axioms raiseUnique
#print axioms raiseInj
end FiniteTypes.Ordered.High
