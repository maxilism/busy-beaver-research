-- maxilism | CC BY 4.0 for original contributions
import BRead

/- Initial inclusion from first disagreement. There is no collection here:
   the tests name only the two books, and we reason directly about their
   columns of predecessors. Of the local laws only uniqueness is used. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
open Ordered (casesF impRen)
open Ordered.High (eqMove)
variable {g : Ctx} {k : Lev} {R N : Rule k} {B U : V g (book k)}
variable {x y z : V g k} {M P d : Nat} {Γ : Hyps g} {A : Form g}

private theorem skip₂ {a b : Form g} (h : A ∈ Γ) : A ∈ a::b::Γ :=
  .tail _ (.tail _ h)

private theorem reverseCols (c : cols B U x y ∈ Γ) : RPrv M P 12 Γ (cols U B y x) := by
  apply RPrv.allI
  have j := more_mem k c
  rw [Form.up,colsRen] at j
  unfold cols at j
  refine RPrv.allE j .z ?_
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ltRen]
  exact RPrv.andI (.andE (.head _) (.hyp (.tail _ (.head _)))) (.andE (.head _) (.hyp (.head _)))

/- A point of B matched in U cannot be bad in the reverse direction. -/
private theorem blocked (b : bad U B y ∈ Γ) (i : pt B y ∈ Γ) (c : cols B U y y ∈ Γ) :
    RPrv M P 14 Γ A := by
  refine RPrv.andE b ?_
  exact RPrv.negE (.tail _ (.head _)) (.andI (.hyp (skip₂ i)) (reverseCols (skip₂ c)))

private theorem blockedEarlier (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ)
    (p : past B U x ∈ Γ) (b : bad U B y ∈ Γ) (j : lt B y x ∈ Γ) :
    RPrv M P 25 Γ A := by
  refine RPrv.have' (agree B U y) (Nat.le_trans (agreeSize _ _ _) (by omega))
    ((pastAt p j).mono (by decide)) ?_
  refine RPrv.have' ((pt B y).conj (pt B x)) ?_
    ((endsOf (.tail _ l) (.tail _ j)).mono (by decide)) ?_
  · have := ptSize B y; have := ptSize B x; rw [sz]; omega
  refine RPrv.andE (.head _) (RPrv.andE (skip₂ (.tail _ (.head _))) ?_)
  exact (blocked (skip₂ (skip₂ (skip₂ b))) (skip₂ (.head _)) (.tail _ (.head _))).mono (by decide)

/- If a matched z before x is y or comes after y in U, then y was
   already before x in B. Equality here is extensional at sort k. -/
private theorem behind (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ)
    (c : cols B U z z ∈ Γ) (j : lt B z x ∈ Γ) (a : (Eqv z y).or (lt U y z) ∈ Γ) :
    RPrv M P (2*typeSlot k+330) Γ (lt B y x) := by
  refine RPrv.orE a ?_ ?_
  · let F := lt (.s B : V (k::g) _) .z (.s x)
    have r (v : V g k) : F.atV v = lt B v x := by simp only [F,Form.atV,ltRen]; rfl
    have e : dep F ≤ typeSlot k + 150 := Nat.le_trans (dep_sz _) (ltSize _ _ _)
    rw [← r z] at j
    rw [← r y]
    exact (eqMove F (x:=z) (y:=y) (by omega) (.head _) (.tail _ j)).mono (by omega)
  · refine RPrv.have' (lt B y z) (Nat.le_trans (ltSize _ _ _) (by omega)) ?_ ?_
    · refine RPrv.have' ((lt B y z).iffF (lt U y z)) ?_
        ((colsAt (.tail _ c) y).mono (by omega)) (RPrv.iff2 (.head _) (.hyp (.tail _ (.head _))))
      have := ltSize B y z; have := ltSize U y z; rw [sz_iff]; omega
    exact (chainOf (skip₂ l) (.head _) (skip₂ j)).mono (by omega)

private theorem beforeBad (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ) (u : lin U ∈ Γ)
    (p : past B U x ∈ Γ) (b : bad U B y ∈ Γ) (j : lt B z x ∈ Γ) :
    RPrv M P (2*typeSlot k+350) Γ (lt U z y) := by
  refine RPrv.have' (agree B U z) (Nat.le_trans (agreeSize _ _ _) (by omega))
    ((pastAt p j).mono (by omega)) ?_
  refine RPrv.andE (.head _) (RPrv.andE (skip₂ (.tail _ b)) ?_)
  refine RPrv.have' (tri U z y) (Nat.le_trans (triSize _ _ _) (by omega))
    ((triOf (skip₂ (skip₂ (.tail _ u))) (skip₂ (.head _)) (.head _)).mono (by omega)) ?_
  unfold tri
  refine RPrv.orE (.head _) (.hyp (.head _)) ?_
  refine RPrv.have' (lt B y x) (Nat.le_trans (ltSize _ _ _) (by omega)) ?_ ?_
  · exact (behind w (skip₂ (skip₂ (skip₂ (.tail _ l)))) (skip₂ (skip₂ (.tail _ (.head _))))
      (skip₂ (skip₂ (skip₂ (.tail _ j)))) (.head _)).mono (by omega)
  · exact (blockedEarlier w (skip₂ (skip₂ (skip₂ (skip₂ l)))) (skip₂ (skip₂ (skip₂ (skip₂ p))))
      (skip₂ (skip₂ (skip₂ (skip₂ b)))) (.head _)).mono (by omega)

private theorem beforeEarly (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ) (u : lin U ∈ Γ)
    (a : early B U x ∈ Γ) (b : early U B y ∈ Γ) (j : lt B z x ∈ Γ) :
    RPrv M P (2*typeSlot k+352) Γ (lt U z y) := by
  refine RPrv.andE a (RPrv.andE (skip₂ b) ?_)
  exact beforeBad w (skip₂ (skip₂ l)) (skip₂ (skip₂ u)) (skip₂ (.tail _ (.head _))) (.head _) (skip₂ (skip₂ j))

private theorem earlySame (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ) (u : lin U ∈ Γ)
    (a : early B U x ∈ Γ) (b : early U B y ∈ Γ) :
    RPrv M P (2*typeSlot k+358) Γ (samePast B U x y) := by
  refine RPrv.andI ?_ (.andE a (.hyp (.tail _ (.head _))))
  apply RPrv.allI
  have l' := more_mem k l
  have u' := more_mem k u
  have a' := more_mem k a
  have b' := more_mem k b
  rw [Form.up,linRen] at l' u'
  rw [Form.up,earlyRen] at a' b'
  exact RPrv.iffI (beforeEarly w (.tail _ l') (.tail _ u') (.tail _ a') (.tail _ b') (.head _))
    (beforeEarly w (.tail _ u') (.tail _ l') (.tail _ b') (.tail _ a') (.head _))

#print axioms earlySame

/- Equal labels with equal columns would match. Move the point and
   the left column together by the extensional substitution theorem. -/
private theorem atEqual (w : typeSlot k + 500 ≤ M) (a : early B U x ∈ Γ)
    (b : early U B y ∈ Γ) (s : samePast B U x y ∈ Γ) (e : Eqv x y ∈ Γ) :
    RPrv M P (2*typeSlot k+330) Γ A := by
  let F := (pt (.s B : V (k::g) _) .z).conj (cols (.s B) (.s U) .z (.s y))
  have r (v : V g k) : F.atV v = (pt B v).conj (cols B U v y) := by
    simp only [F,Form.atV,Form.ren,ptRen,colsRen]; rfl
  have t : sz F ≤ typeSlot k + 151 := by
    have := ptSize (.s B : V (k::g) _) .z
    have := colsSize (.s B : V (k::g) _) (.s U) .z (.s y)
    simp only [F,sz]; omega
  have := dep_sz F
  refine RPrv.have' (F.atV y) (by rw [sz_atV]; omega) ?_ ?_
  · refine RPrv.have' (F.atV x) (by rw [sz_atV]; omega) ?_
      ((eqMove F (x:=x) (y:=y) (by omega) (.tail _ e) (.head _)).mono (by omega))
    rw [r]
    exact RPrv.andI (.andE a (.andE (.head _) (.hyp (.head _)))) (.andE s (.hyp (.head _)))
  rw [r]
  refine RPrv.andE (.head _) (RPrv.andE (skip₂ (.tail _ b)) ?_)
  exact (blocked (.head _) (skip₂ (.head _)) (skip₂ (.tail _ (.head _)))).mono (by omega)

private theorem earlyTick (w : cost R + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : early B U x ∈ Γ) : RPrv M P 8 Γ (tick R B x) := by
  refine RPrv.have' (obey R B) (Nat.le_trans (obeySize _ _) (by omega))
    ((obeyOf a).mono (by decide)) ?_
  refine RPrv.andE (.tail _ e) (RPrv.andE (.head _) ?_)
  exact tickOf (skip₂ (skip₂ (.head _))) (.head _)

private theorem earlyFalse (f : Laws R N M P d) (w : cost R + 500 ≤ M)
    (a : valid R B ∈ Γ) (b : valid R U ∈ Γ) (e : early B U x ∈ Γ) (j : early U B y ∈ Γ) :
    RPrv M P (d+2*cost R+400) Γ A := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  refine RPrv.have' (lin B) (Nat.le_trans (linSize _) (by omega)) ((linOf a).mono (by omega)) ?_
  refine RPrv.have' (lin U) (Nat.le_trans (linSize _) (by omega)) ((linOf (.tail _ b)).mono (by omega)) ?_
  refine RPrv.have' (samePast B U x y) (Nat.le_trans (samePastSize _ _ _ _) (by omega))
    ((earlySame (by omega) (.tail _ (.head _)) (.head _) (skip₂ e) (skip₂ j)).mono (by omega)) ?_
  refine RPrv.have' (Eqv x y) (Nat.le_trans (sz_Eqv _ _) (by omega)) ?_ ?_
  · refine RPrv.have' (tick R B x) (Nat.le_trans (tickSize _ _ _) (by omega))
      ((earlyTick w (skip₂ (.tail _ a)) (skip₂ (.tail _ e))).mono (by omega)) ?_
    refine RPrv.have' (tick R U y) (Nat.le_trans (tickSize _ _ _) (by omega))
      ((earlyTick w (skip₂ (skip₂ b)) (skip₂ (skip₂ j))).mono (by omega)) ?_
    exact (f.unique (skip₂ (skip₂ (.head _))) (skip₂ (.tail _ (.head _))) (skip₂ (.head _))
      (.tail _ (.head _)) (.head _)).mono (by omega)
  exact (atEqual (by omega) (skip₂ (skip₂ e)) (skip₂ (skip₂ j)) (.tail _ (.head _)) (.head _)).mono (by omega)

#print axioms earlyFalse

private theorem noBad (w : typeSlot k + 500 ≤ M)
    (h : (Form.ex k (bad (.s B) (.s U) .z)).neg ∈ Γ) : RPrv M P 10 Γ (Birth.initial B U) := by
  apply RPrv.allI
  apply RPrv.impI
  refine RPrv.contra ?_ ?_
  · exact RPrv.negE (skip₂ (more_mem k h)) (.exHere (.andI (.hyp (.tail _ (.head _))) (.hyp (.head _))))
  · have := agreeSize (.s B : V (k::g) _) (.s U) .z; omega

private theorem getEarly (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (h : (Birth.initial B U).neg ∈ Γ) : RPrv M P 14 Γ (.ex k (early (.s B) (.s U) .z)) := by
  refine RPrv.have' (compareTest B) (Nat.le_trans (compareTestSize _) (by omega))
    ((cmpOf a).mono (by decide)) ?_
  unfold compareTest
  refine RPrv.allE (.head _) U ?_
  simp only [Form.atV,impRen,Form.ren,badRen,earlyRen]
  refine RPrv.mp (.head _) (RPrv.contra ?_ ?_)
  · exact RPrv.negE (skip₂ (.tail _ h)) (noBad w (.head _))
  · have := badSize (.s B : V (k::g) _) (.s U) .z
    change sz (Form.ex k (bad (.s B) (.s U) .z)) + 1 ≤ M
    rw [sz]; omega

private theorem chooseEarly (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (h : (Birth.initial B U).neg ∈ Γ)
    (p : RPrv M P (d+14) (early (.s B) (.s U) .z::more k Γ) (A.up k)) :
    RPrv M P (d+16) Γ A := by
  refine RPrv.have' (Form.ex k (early (.s B) (.s U) .z)) ?_
    ((getEarly w a h).mono (by omega)) (RPrv.exE (.head _) ?_)
  · have := earlySize (.s B : V (k::g) _) (.s U) .z; rw [sz]; omega
  · exact p.thin fun _ i => by
      rcases List.mem_cons.mp i with rfl|i
      · exact .head _
      · exact skip₂ i

private theorem earlyAgainst (f : Laws R N M P d) (w : cost R + 500 ≤ M)
    (a : valid R B ∈ Γ) (b : valid R U ∈ Γ) (e : early B U x ∈ Γ)
    (h : (Birth.initial U B).neg ∈ Γ) : RPrv M P (d+2*cost R+402) Γ A := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  refine chooseEarly (by omega) b h ?_
  have a' := more_mem k a
  have b' := more_mem k b
  have e' := more_mem k e
  rw [Form.up,validRen] at a' b'
  rw [Form.up,earlyRen] at e'
  exact earlyFalse f w (.tail _ a') (.tail _ b') (.tail _ e') (.head _)

/-- Two valid books for the same deterministic rule are comparable by
    initial inclusion on the actual labels. -/
theorem comparable (f : Laws R N M P d) (w : cost R + 500 ≤ M)
    (a : valid R B ∈ Γ) (b : valid R U ∈ Γ) :
    RPrv M P (d+20*cost R+3000) Γ ((Birth.initial B U).or (Birth.initial U B)) := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  refine RPrv.mono (d:=d+2*cost R+407) ?_ (by omega)
  refine casesF (Birth.initial B U) (by have := initialSize B U; omega)
    (.orL (.hyp (.head _))) (.orR (RPrv.contra ?_ (by have := initialSize U B; omega)))
  refine chooseEarly (by omega) (skip₂ a) (.tail _ (.head _)) ?_
  have a' := more_mem k a
  have b' := more_mem k b
  rw [Form.up,validRen] at a' b'
  simp only [more,List.map_cons,Form.up,Form.ren,initialRen]
  exact earlyAgainst f w (.tail _ (skip₂ a')) (.tail _ (skip₂ b')) (.head _) (.tail _ (.head _))

#print axioms comparable
end FiniteTypes.Birth
