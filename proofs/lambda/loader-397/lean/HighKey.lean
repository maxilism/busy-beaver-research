-- maxilism | CC BY 4.0 for original contributions
import Append

/- Lift numerical keys by repeated singleton formation. The only free
   parameter of each collecting formula is a number. Adapted from the
   embedding argument in Code.lean. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}

theorem keyLow (u : Le n t) (x : VN g) :
    Low (typeSlot t) (Emb u (.z : V (t::g) t) (.s x)) := by
  refine ⟨[n], Emb u .z (.s .z), put (fun {_} (v : V [] _) => nomatch v) x, ?_, ?_⟩
  · have h := typeSlot_pos t
    simp only [high,typeSlot]; omega
  · rw [Emb_ren]; rfl

theorem keyExists (u : Le n t) (x : VN g) (w : 7*typeSlot t ≤ M) :
    RPrv M P 2 Γ (.ex t (Emb u .z (.s x))) := by
  cases u with
  | refl =>
    refine RPrv.exI x ?_
    rw [Emb_atV,Emb_refl]
    exact RPrv.arith fun _ _ => rfl
  | @up k u =>
    have a := sz_Emb u (.z : V (k::g) k) (.s x)
    refine RPrv.collectI _ (keyLow u x) (by simp only [typeSlot] at w; omega)
      (RPrv.exHere ?_)
    unfold setDef
    rw [Emb_step,Emb_ren]
    exact .hyp (.head _)

theorem keyUnique (u : Le n t) {k k' : V g t} {x : VN g}
    (a : Emb u k x ∈ Γ) (b : Emb u k' x ∈ Γ) : RPrv M P 13 Γ (Eqv k k') := by
  cases u with
  | refl =>
    rw [Emb_refl] at a b
    exact RPrv.arith fun _ h => Eq.trans (h _ a) (Eq.symm (h _ b))
  | @up j u =>
    have p := more_mem j a
    have q := more_mem j b
    rw [Emb_step,IsSet_up] at p q
    apply RPrv.allI
    apply RPrv.iffI
    · exact RPrv.setI (.tail _ q) .z (RPrv.setE (.tail _ p) .z (.hyp (.head _)))
    · exact RPrv.setI (.tail _ p) .z (RPrv.setE (.tail _ q) .z (.hyp (.head _)))

theorem keyInj (u : Le n t) (w : 7*typeSlot t ≤ M) {k : V g t} {x y : VN g}
    (a : Emb u k x ∈ Γ) (b : Emb u k y ∈ Γ) : RPrv M P (4*typeSlot t) Γ (eqF x y) := by
  induction u generalizing g with
  | refl =>
    rw [Emb_refl] at a b
    exact RPrv.arith fun _ h => Eq.trans (Eq.symm (h _ a)) (h _ b)
  | @up j u ih =>
    have l := typeSlot_pos j
    have s := sz_Emb u (.z : V (j::g) j) (.s x)
    have t' := sz_Emb u (.z : V (j::g) j) (.s y)
    simp only [typeSlot,Nat.mul_add,Nat.mul_one] at w ⊢
    refine RPrv.have' (.ex j (Emb u .z (.s x))) (by simp only [sz]; omega)
      ((keyExists u x (by omega)).mono (by omega)) (RPrv.exE (.head _) ?_)
    have p := more_mem j a
    have q := more_mem j b
    rw [Emb_step,IsSet_up,Emb_ren] at p q
    refine RPrv.have' (.mem (.s k) .z) (by simp only [sz]; omega) ?_ ?_
    · refine (RPrv.setI (d:=0) (.tail _ (.tail _ p)) .z ?_).mono (by omega)
      rw [Emb_atV]
      exact .hyp (.head _)
    refine RPrv.have' (Emb u .z (.s y)) (by omega) ?_ ?_
    · have r := RPrv.setE (M:=M) (P:=P) (d:=0)
        (.tail (Form.mem (.s k) .z) (.tail (Emb u .z (.s x))
          (.tail (Form.up j (.ex j (Emb u .z (.s x)))) q))) .z (.hyp (.head _))
      rw [Emb_atV] at r
      exact r.mono (by omega)
    · exact ih (by omega) (.tail _ (.tail _ (.head _))) (.head _)

#print axioms keyExists
#print axioms keyUnique
#print axioms keyInj
end FiniteTypes.Ordered.High
