-- maxilism | CC BY 4.0 for original contributions
import EData

/- Priority preserves locality. A competing output is ruled out by
   existence of any output of the preferred action. No extra support
   or well-order assumption is needed for this test. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g : Ctx} {t : Lev} {Γ : Hyps g} {K M P d : Nat} {A D : Act t}
variable {S T : View t g} {x y : V g (cell t)}

private theorem pickUnique (p : Local A K M P d) (q : Local D K M P d)
    (l : lin S.base ∈ Γ) (i : (pick A D).run S x ∈ Γ) (j : (pick A D).run S y ∈ Γ) :
    RPrv M P (d+500) Γ (Eqv x y) := by
  rw [pickRun] at i j
  refine RPrv.orE i (.orE (.tail _ j) ?_ ?_) (.orE (.tail _ j) ?_ ?_)
  · exact (p.unique (by inn) (.tail _ (.head _)) (.head _)).mono (by omega)
  · refine RPrv.andE (.head _) (.negE (.head _) (.exI x ?_))
    rw [firesAt]
    exact .hyp (by inn)
  · refine RPrv.andE (.tail _ (.head _)) (.negE (.head _) (.exI y ?_))
    rw [firesAt]
    exact .hyp (by inn)
  · refine RPrv.andE (.head _) (.andE (.tail _ (.tail _ (.tail _ (.head _)))) ?_)
    exact (q.unique (by inn) (.tail _ (.head _)) (by inn)).mono (by omega)

/- Lift pointwise agreement through the existential defining fires. -/
private theorem stableFires (p : Local A K M P d) (w : A.size + 4 ≤ M)
    (l : lin S.base ∈ Γ) (r : lin T.base ∈ Γ) (e : works S T ∈ Γ) :
    RPrv M P (d+10) Γ ((fires A S).iffF (fires A T)) := by
  have l' := more_mem (cell t) l
  have r' := more_mem (cell t) r
  have e' := more_mem (cell t) e
  rw [Form.up,linRen] at l' r'
  rw [Form.up,worksRen] at e'
  let S' := S.ren (wk (cell t))
  let T' := T.ren (wk (cell t))
  have h : sz ((A.run S' .z).iffF (A.run T' .z)) ≤ M := by
    have := A.bound S' .z; have := A.bound T' .z; rw [sz_iff]; omega
  apply RPrv.iffI
  all_goals
    refine RPrv.exE (.head _) (RPrv.exHere ?_)
    refine RPrv.have' _ h ((p.stable .z (.tail _ (.tail _ l')) (.tail _ (.tail _ r'))
      (.tail _ (.tail _ e'))).mono (by omega)) ?_
  · exact RPrv.iff1 (.head _) (.hyp (.tail _ (.head _)))
  · exact RPrv.iff2 (.head _) (.hyp (.tail _ (.head _)))

private theorem priorityCongr {a b c a' b' c' : Form g}
    (i : a.iffF a' ∈ Γ) (j : b.iffF b' ∈ Γ) (k : c.iffF c' ∈ Γ) :
    RPrv M P 13 Γ ((a.or (b.neg.conj c)).iffF (a'.or (b'.neg.conj c'))) := by
  apply RPrv.iffI
  · refine RPrv.orE (.head _) (.orL (.iff1 (by inn) (.hyp (.head _)))) ?_
    refine RPrv.orR (.andE (.head _) (.andI (.negI ?_) ?_))
    · exact RPrv.negE (.tail _ (.head _)) (.iff2 (by inn) (.hyp (.head _)))
    · exact RPrv.iff1 (by inn) (.hyp (.tail _ (.head _)))
  · refine RPrv.orE (.head _) (.orL (.iff2 (by inn) (.hyp (.head _)))) ?_
    refine RPrv.orR (.andE (.head _) (.andI (.negI ?_) ?_))
    · exact RPrv.negE (.tail _ (.head _)) (.iff1 (by inn) (.hyp (.head _)))
    · exact RPrv.iff2 (by inn) (.hyp (.tail _ (.head _)))

private theorem pickStable (p : Local A K M P d) (q : Local D K M P d)
    (w : (pick A D).size + 500 ≤ M) (x : V g (cell t))
    (l : lin S.base ∈ Γ) (r : lin T.base ∈ Γ) (e : works S T ∈ Γ) :
    RPrv M P (d+500) Γ (((pick A D).run S x).iffF ((pick A D).run T x)) := by
  change max (typeSlot t+2) (max A.size D.size)+6+500 ≤ M at w
  rw [pickRun,pickRun]
  refine RPrv.have' ((A.run S x).iffF (A.run T x)) ?_ ((p.stable x l r e).mono (by omega)) ?_
  · have := A.bound S x; have := A.bound T x; rw [sz_iff]; omega
  refine RPrv.have' ((fires A S).iffF (fires A T)) ?_
    ((stableFires p (by omega) (.tail _ l) (.tail _ r) (.tail _ e)).mono (by omega)) ?_
  · have := firesSize A S; have := firesSize A T; rw [sz_iff]; omega
  refine RPrv.have' ((D.run S x).iffF (D.run T x)) ?_
    ((q.stable x (by inn) (by inn) (by inn)).mono (by omega)) ?_
  · have := D.bound S x; have := D.bound T x; rw [sz_iff]; omega
  exact (priorityCongr (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.head _)).mono (by omega)

/-- Left-biased choice of two local actions is again local. -/
theorem pickLocal (p : Local A K M P d) (q : Local D K M P d)
    (w : (pick A D).size + 500 ≤ M) : Local (pick A D) K M P (d+500) where
  unique := pickUnique p q
  stable := pickStable p q w
  new := by
    intro g Γ S x l i
    rw [pickRun] at i
    refine RPrv.orE i ((p.new (.tail _ l) (.head _)).mono (by omega)) (.andE (.head _) ?_)
    exact (q.new (by inn) (.tail _ (.head _))).mono (by omega)
  safe := by
    intro g Γ B i u v x y z big l a b m
    rw [Act.priorAt,pickRun] at a
    refine RPrv.orE a ?_ (.andE (.head _) ?_)
    · refine (p.safe u v big (.tail _ l) ?_ (.tail _ b) (.tail _ m)).mono (by omega)
      rw [Act.priorAt]
      exact .head _
    · refine (q.safe u v big (by inn) ?_ (by inn) (by inn)).mono (by omega)
      rw [Act.priorAt]
      exact .tail _ (.head _)

#print axioms stableFires
#print axioms pickLocal
end FiniteTypes.Birth
