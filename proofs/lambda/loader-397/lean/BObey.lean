-- maxilism | CC BY 4.0 for original contributions
import BExtend

/- A rule seeing only the ordered past is inherited by every initial
   inclusion, both into the union and under one-point extension. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
variable {g : Ctx} {k : Lev} {M P d u : Nat} {Γ : Hyps g} {R N : Rule k}
variable {B U : V g (book k)} {x y c : V g k}

private theorem pastIncl (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ)
    (i : Birth.initial B U ∈ Γ) : RPrv M P 24 Γ (past B U x) := by
  refine .allI (.impI ?_)
  have l' := more_mem k l; have i' := more_mem k i
  rw [Form.up,linRen] at l'
  rw [Form.up,initialRen] at i'
  have p := ptSize (wk k B) .z; have q := ptSize (wk k B) (.s x)
  refine RPrv.have' _ (by rw [sz]; omega) ((endsOf (.tail _ l') (.head _)).mono (by decide)) ?_
  exact .andE (.head _) ((initAt (by inn) (.head _)).mono (by decide))

theorem sameIncl (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ)
    (i : Birth.initial B U ∈ Γ) (p : pt B x ∈ Γ) : RPrv M P 25 Γ (samePast B U x x) := by
  refine .andI ?_ (pastIncl w l i)
  refine RPrv.have' _ (Nat.le_trans (agreeSize B U x) (by omega)) ((initAt i p).mono (by decide)) ?_
  exact .andE (.head _) (.hyp (.tail _ (.head _)))

theorem inheritAt (f : Laws R N M P d) (w : cost R + 500 ≤ M) (v : valid R B ∈ Γ)
    (j : lin U ∈ Γ) (i : Birth.initial B U ∈ Γ) (p : pt B x ∈ Γ) :
    RPrv M P (d+30) Γ (tick R U x) := by
  have b : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine .andE v (.andE (.tail _ (.head _)) ?_)
  refine RPrv.have' (samePast B U x x) (Nat.le_trans (samePastSize _ _ _ _) (by omega))
    ((sameIncl b (by inn) (by inn) (by inn)).mono (by omega)) ?_
  refine RPrv.have' (tick R B x) (Nat.le_trans (tickSize _ _ _) (by omega))
    ((tickOf (by inn) (by inn)).mono (by omega)) ?_
  exact (f.move (by inn) (by inn) (.tail _ (.head _)) (.head _)).mono (by omega)

/-- The induction hypothesis for initial inclusion is used once under
    the binder introducing the source of a union point. -/
theorem obeyJoin (f : Laws R N M P d) (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ) (l : lin U ∈ Γ)
    (p : ∀ {h : Ctx} {Δ : Hyps h} {B U : V h (book k)}, joined R U ∈ Δ → valid R B ∈ Δ →
      RPrv M P u Δ (Birth.initial B U)) : RPrv M P (max u d + 50) Γ (obey R U) := by
  refine .allI (.impI ?_)
  have j' := more_mem k j
  rw [Form.up,joinedRen] at j'
  have a := ptSize (wk k U) .z
  have b := memberSize R (.z : V (k::g) k)
  have e : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((joinPt (.tail _ j') .z).mono (by omega)) ?_
  refine .andE (.head _) (.impE (.head _) (.hyp (by inn)) (.exE (.head _) (.andE (.head _) ?_)))
  rw [Form.up,tickRen]
  have z := more_mem (book k) j'
  rw [Form.up,joinedRen] at z
  have l' := more_mem (book k) (more_mem k l)
  simp only [Form.up,linRen] at l'
  refine RPrv.have' (Birth.initial .z (.s (.s U))) (Nat.le_trans (initialSize _ _) (by omega))
    ((p ?_ (.head _)).mono (by omega)) ?_
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ z)))))))
  refine (inheritAt f w (.tail _ (.head _)) ?_ (.head _) (.tail _ (.tail _ (.head _)))).mono (by omega)
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ l'))))))))

private theorem moveLast (w : cost R + 500 ≤ M) (eq : Eqv x c ∈ Γ) (t : tick R U c ∈ Γ) :
    RPrv M P (2*cost R+330) Γ (tick R U x) := by
  have s := sz_Eqv c x
  have b : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  let a := tick R (.s U) .z
  have e (z : V g k) : a.atV z = tick R U z := by rw [Form.atV,show a = _ from rfl,tickRen]; rfl
  have h := dep_sz a
  have h' : sz a ≤ cost R+150 := tickSize _ _ _
  refine RPrv.have' (Eqv c x) (by omega) ((Ordered.High.eqSymm eq).mono (by omega)) ?_
  rw [← e] at t ⊢
  exact (Ordered.High.eqMove a (by omega) (.head _) (.tail _ t)).mono (by omega)

theorem obeyPlus (f : Laws R N M P d) (w : cost R + 500 ≤ M) (v : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (l : lin U ∈ Γ) (i : fullPast B U c ∈ Γ) (t : tick N B c ∈ Γ) :
    RPrv M P (d+2*cost R+380) Γ (obey R U) := by
  have b : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine .allI (.impI ?_)
  have v' := more_mem k v; have e' := more_mem k e; have l' := more_mem k l
  have i' := more_mem k i; have t' := more_mem k t
  simp only [Form.up,validRen,extendRen,linRen,fullPastRen,tickRen] at v' e' l' i' t'
  have h := ptSize (wk k U) .z; have h' := topPtSize (wk k B) (wk k c) .z
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((extPt (.tail _ e') .z).mono (by omega)) ?_
  refine .andE (.head _) (.impE (.head _) (.hyp (by inn)) (.orE (.head _) ?_ ?_))
  · refine .andE (i:=show fullPast (.s B) (.s U) (.s c) ∈ _ by inn) ?_
    exact (inheritAt f w (by inn) (by inn) (.tail _ (.head _)) (by inn)).mono (by omega)
  · refine .andE (i:=show valid R (.s B) ∈ _ by inn) ?_
    refine RPrv.have' (tick R (.s U) (.s c)) (Nat.le_trans (tickSize _ _ _) (by omega))
      ((f.last (.head _) (by inn) (by inn) (by inn)).mono (by omega)) ?_
    exact (moveLast w (by inn) (.head _)).mono (by omega)

#print axioms sameIncl
#print axioms obeyJoin
#print axioms obeyPlus
end FiniteTypes.Birth
