-- maxilism | CC BY 4.0 for original contributions
import SRead
import SBind

/- Once all parameters are fixed, an eligible label tags an *existing*
   set with the exact relativized definition on that view. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h l : Ctx} {i t : Lev} {M P K : Nat} {Γ : Hyps h}

def defines (S : View t h) (a : Form (i::g)) (ρ : Ren g h) (x : V h (pwr i)) :=
  IsSet x ((Chart.here S).exactAt (a.ren (lift i ρ)))

theorem definesRen (S : View t h) (a : Form (i::g)) (ρ : Ren g h) (x : V h (pwr i)) (σ : Ren h l) :
    (defines S a ρ x).ren σ = defines (S.ren σ) a (thenR ρ σ) (σ x) := by
  rw [defines,IsSet_ren,Chart.exactRen,defines,Chart.ren]
  have e : (a.ren (lift i ρ)).ren (lift i σ) = a.ren (lift i (thenR ρ σ)) := by
    rw [ren_ren]; apply ren_ext; intro j v; cases v <;> rfl
  rw [e]

theorem definesSize (u : Le (pwr i) t) (S : View t h) (a : Form (i::g)) (ρ : Ren g h) (x : V h (pwr i)) :
    sz (defines S a ρ x) ≤ 7*typeSlot t+2*sz a+190 := by
  have e := (Chart.here S).exactSize (a.ren (lift i ρ))
  have := High.raiseSlot u
  rw [defines,sz_IsSet]; rw [sz_ren,Chart.cap] at e; simp only [typeSlot] at this; omega

def leaf (u : Le (pwr i) t) (a : Form (i::g)) : Prog t g where
  run S ρ z := (S.has z).neg.conj (.ex (pwr i) ((tag u (.s z) .z).conj
    (defines (S.ren (wk (pwr i))) a (thenR ρ (wk (pwr i))) .z)))
  ren S ρ z σ := by simp only [Form.ren,View.hasRen,tagRen,definesRen,View.renRen]; rfl
  size := 7*typeSlot t+2*sz a+200
  bound S ρ z := by
    have := S.hasSize z; have := High.raiseSlot u
    have := tagSize u (.s z : V (pwr i::_) _) .z
    have y := definesSize u (S.ren (wk (pwr i))) a (thenR ρ (wk (pwr i))) .z
    simp only [sz]
    refine Nat.add_le_add_right (Nat.max_le.mpr ⟨by omega,?_⟩) 1
    refine Nat.add_le_add_right (Nat.max_le.mpr ⟨by omega,?_⟩) 1
    exact Nat.add_le_add_right (Nat.max_le.mpr ⟨by omega,Nat.le_trans y (by omega)⟩) 1

theorem leafRun (u : Le (pwr i) t) (a : Form (i::g)) (S : View t h) (ρ : Ren g h) (z : V h (cell t)) :
    (leaf u a).run S ρ z = (S.has z).neg.conj (.ex (pwr i) ((tag u (.s z) .z).conj
      (defines (S.ren (wk (pwr i))) a (thenR ρ (wk (pwr i))) .z))) := rfl

theorem leafSize (u : Le (pwr i) t) (a : Form (i::g)) : (leaf u a).size = 7*typeSlot t+2*sz a+200 := rfl

variable {S T : View t h} {z y : V h (cell t)} {u : Le (pwr i) t} {a : Form (i::g)} {ρ : Ren g h}

theorem leafStable (u : Le (pwr i) t) (a : Form (i::g)) (w : 7*typeSlot t+1000 ≤ M)
    (ρ : Ren g h) (z : V h (cell t)) (e : works S T ∈ Γ) :
    RPrv M P (200+20*sz a+60) Γ (((leaf u a).run S ρ z).iffF ((leaf u a).run T ρ z)) := by
  have p : Chart.Aligned M (.here S) (.here T) Γ := .both w e
  have h := (p.up (pwr i)).sets (P:=P) .z (a.ren (lift i (thenR ρ (wk (pwr i)))))
  rw [sz_ren] at h
  rw [leafRun,leafRun]
  refine andCoin ((negCoin (worksAt S T z e)).mono (by omega)) ?_
  refine exCoin (andCoin ((sameCoin (d:=0) _).mono (by omega)) ?_)
  exact h.mono (by omega)

private theorem defEq {x x' : V h (pwr i)} (p : defines S a ρ x ∈ Γ) (q : defines S a ρ x' ∈ Γ) :
    RPrv M P 13 Γ (Eqv x x') := by
  unfold defines at p q
  have e := more_mem i p; have f := more_mem i q
  rw [IsSet_up] at e f
  refine .allI (.iffI ?_ ?_)
  · exact .setI (.tail _ f) .z (.setE (.tail _ e) .z (.hyp (.head _)))
  · exact .setI (.tail _ e) .z (.setE (.tail _ f) .z (.hyp (.head _)))

theorem leafUnique (w : 7*typeSlot t+1000 ≤ M) (p : (leaf u a).run S ρ z ∈ Γ)
    (q : (leaf u a).run S ρ y ∈ Γ) : RPrv M P (100*typeSlot t+600) Γ (Eqv z y) := by
  rw [leafRun] at p q
  refine RPrv.andE p (RPrv.andE (.tail _ (.tail _ q)) ?_)
  refine RPrv.exE (.tail _ (.tail _ (.tail _ (.head _)))) (RPrv.andE (.head _) ?_)
  refine RPrv.exE (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (RPrv.andE (.head _) ?_)
  rw [Eqv_up,Eqv_up]
  let x : V (pwr i::pwr i::h) (pwr i) := .s .z
  have t' := High.raiseSlot u
  refine RPrv.have' (Eqv x .z) (by have := sz_Eqv x .z; omega) ?_ ?_
  · simp only [more,List.map_cons,Form.up,Form.ren,definesRen,View.renRen]
    exact (defEq (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))).mono (by omega)
  · simp only [more,List.map_cons,Form.up,Form.ren,tagRen]
    refine RPrv.mono (d:=100*typeSlot t+500) ?_ (by omega)
    exact tagUniqueEq u (x:=x) (x':=.z) (by omega) (by inn) (by inn) (.head _)

#print axioms leafStable
#print axioms leafUnique
end FiniteTypes.Birth
