-- maxilism | CC BY 4.0 for original contributions
import HighData
import HighPair
import HighKey

/- A lifted key may have several witnesses. The pair constructor and both
   projections respect extensional equality of these witnesses. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g}
variable {z z' : V g (cell t)} {i j : VN g} {v y : V g t}

theorem codeExists (i : VN g) (v : V g t) (w : 7*typeSlot t+100 ≤ M) :
    RPrv M P (100*typeSlot t+300) Γ (.ex (cell t) (code .z (.s i) (.s v))) := by
  let a := Emb (Le.num t) (.z : V (t::g) t) (.s i)
  have wa : sz (Form.ex t a) ≤ M := by
    have b := sz_Emb (Le.num t) (.z : V (t::g) t) (.s i)
    simp only [a,sz]; omega
  let b := Pair (.z : V (cell t::t::g) (cell t)) (.s .z) (.s (.s v))
  have wb : sz (Form.ex (cell t) b) ≤ M := by
    have c := sz_Pair (.z : V (cell t::t::g) (cell t)) (.s .z) (.s (.s v))
    simp only [b,sz,cell,typeSlot] at c ⊢; omega
  refine RPrv.have' _ wa ((keyExists (Le.num t) i (by omega)).mono (by omega)) ?_
  refine RPrv.exE (.head _) ?_
  refine RPrv.have' _ wb ((pairExists .z (.s v) (by omega)).mono (by omega)) ?_
  refine RPrv.exE (.head _) ?_
  refine RPrv.exHere (b:=(code .z (.s i) (.s v)).ren (keepArg (cell t) t)) ?_
  rw [codeRen]
  unfold code
  refine RPrv.exI (.s .z) ?_
  simp only [Form.atV,Form.ren,Emb_ren,Pair_ren]
  refine RPrv.andI ?_ (.hyp (.head _))
  exact .hyp (.tail _ (.tail _ (Emb.mem (e:=Le.num t) (y:=.z) (x:=.s i) (.head _))))

private theorem twoCodes {c : Form g} (a : code z i v ∈ Γ) (b : code z' j y ∈ Γ)
    (p : ∀ {Δ : Hyps (t::t::g)},
      Emb (Le.num t) (.s .z) (.s (.s i)) ∈ Δ → Pair (.s (.s z)) (.s .z) (.s (.s v)) ∈ Δ →
      Emb (Le.num t) .z (.s (.s j)) ∈ Δ → Pair (.s (.s z')) .z (.s (.s y)) ∈ Δ →
      RPrv M P d Δ ((c.up t).up t)) : RPrv M P (d+4) Γ c := by
  have b' := more_mem t b
  rw [Form.up,codeRen] at b'
  unfold code at a b'
  refine RPrv.exE a ?_
  refine RPrv.andE (.head _) ?_
  refine RPrv.exE (.tail _ (.tail _ (.tail _ b'))) ?_
  refine RPrv.andE (.head _) ?_
  refine p ?_ ?_ (.head _) (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (Emb.mem (e:=Le.num t) (y:=.z) (x:=.s i) (.head _))))
  · exact .tail _ (.tail _ (.tail _ (Pair.mem (p:=.s z) (x:=.z) (q:=.s v) (.tail _ (.head _)))))

private theorem recoverKey {x x' : V g t} (w : 7*typeSlot t+100 ≤ M)
    (e : Emb (Le.num t) x i ∈ Γ) (a : Pair z x v ∈ Γ)
    (f : Emb (Le.num t) x' j ∈ Γ) (b : Pair z x' y ∈ Γ) :
    RPrv M P (100*typeSlot t+296) Γ (eqF i j) := by
  let A := Emb (Le.num t) (.z : V (t::g) t) (.s i)
  have l : dep A ≤ 7*typeSlot t := Nat.le_trans (dep_sz _) (sz_Emb _ _ _)
  have u := sz_Eqv x x'
  have r := sz_Emb (Le.num t) x' i
  refine RPrv.have' (Eqv x x') (by omega) ((pairLeft (by omega) a b).mono (by omega)) ?_
  refine RPrv.have' (Emb (Le.num t) x' i) (by omega) ?_ ?_
  · have h (k : V g t) : A.atV k = Emb (Le.num t) k i := Emb_atV _ _ _ _
    rw [← h x] at e
    rw [← h x']
    exact (eqMove A (by omega) (.head _) (.tail _ e)).mono (by omega)
  · exact (keyInj (Le.num t) (by omega) (.head _) (.tail _ (.tail _ f))).mono (by omega)

theorem codeKey (w : 7*typeSlot t+100 ≤ M) (a : code z i v ∈ Γ) (b : code z j y ∈ Γ) :
    RPrv M P (100*typeSlot t+300) Γ (eqF i j) := by
  refine twoCodes a b ?_
  intro Δ e p f q
  exact recoverKey w e p f q

theorem codeValue (w : 7*typeSlot t+100 ≤ M) (a : code z i v ∈ Γ) (b : code z j y ∈ Γ) :
    RPrv M P (100*typeSlot t+300) Γ (Eqv v y) := by
  refine twoCodes a b ?_
  intro Δ _ p _ q
  rw [Eqv_up,Eqv_up]
  exact (pairRight (by omega) p q).mono (by omega)

private theorem coalesce {x x' : V g t} (w : 7*typeSlot t+100 ≤ M)
    (e : Emb (Le.num t) x i ∈ Γ) (a : Pair z x v ∈ Γ)
    (f : Emb (Le.num t) x' i ∈ Γ) (b : Pair z' x' v ∈ Γ) :
    RPrv M P (100*typeSlot t+296) Γ (Eqv z z') := by
  let A := Pair (.s z : V (t::g) (cell t)) .z (.s v)
  have l : dep A ≤ typeSlot t + 26 := Nat.le_trans (dep_sz _) (sz_Pair _ _ _)
  have u := sz_Eqv x x'
  have r := sz_Pair z x' v
  refine RPrv.have' (Eqv x x') (by omega)
    ((keyUnique (Le.num t) e f).mono (by omega)) ?_
  refine RPrv.have' (Pair z x' v) (by omega) ?_ ?_
  · have h (k : V g t) : A.atV k = Pair z k v := Pair_ren _ _ _ _
    rw [← h x] at a
    rw [← h x']
    exact (eqMove A (by omega) (.head _) (.tail _ a)).mono (by omega)
  · exact (pairUnique (.head _) (.tail _ (.tail _ b))).mono (by omega)

theorem codeUnique (w : 7*typeSlot t+100 ≤ M) (a : code z i v ∈ Γ) (b : code z' i v ∈ Γ) :
    RPrv M P (100*typeSlot t+300) Γ (same z z') := by
  change RPrv M P _ Γ (Eqv z z')
  refine twoCodes a b ?_
  intro Δ e p f q
  rw [Eqv_up,Eqv_up]
  exact coalesce w e p f q

#print axioms codeExists
#print axioms codeKey
#print axioms codeValue
#print axioms codeUnique
end FiniteTypes.Ordered.High
