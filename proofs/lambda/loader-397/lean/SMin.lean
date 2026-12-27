-- maxilism | CC BY 4.0 for original contributions
import SBind
import SFinal

/- At the final union we can minimize the eligible arguments of a
   parameterized program. Unlike local uniqueness, this uses an actual
   well-order test, but no inhabitant of the guard need be assumed. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h : Ctx} {i t : Lev} {Γ : Hyps h} {M P : Nat} {S : View t h}
  {F : Prog t (i::g)} {ρ : Ren g h} {x : V h i} {B : V h (book (cell t))} {R : Rule (cell t)}

private def ranker (R : Rule (cell t)) : (i : Lev) → typeSlot i ≤ typeSlot t → Form [i,i]
  | n, _ => High.numberOrder
  | pwr i, u => compareOn R (toLevel (pwr i) t u)

private theorem rankScale (R : Rule (cell t)) (u : typeSlot i ≤ typeSlot t) :
    High.scale (Guard.carrier (guards R) i) (ranker R i u) ≤ scale R := by
  cases i with
  | n => change 121 ≤ scale R; unfold scale; omega
  | pwr i =>
    rw [Guard.carrier,guardsAt R (toLevel (pwr i) t u)]
    exact pullSize _ _

private theorem rankWO (u : typeSlot i ≤ typeSlot t) (w : scale R+500 ≤ M)
    (j : joined R B ∈ Γ) (v : valid R B ∈ Γ) :
    RPrv M P (100*scale R+6010) Γ (High.wo (Guard.carrier (guards R) i) (ranker R i u)) := by
  cases i with
  | n => exact (High.baseFree (by omega)).mono (by omega)
  | pwr i =>
    have c : cost R ≤ scale R := by unfold scale; omega
    have cw : cost R+500 ≤ M := by omega
    rw [Guard.carrier,guardsAt R (toLevel (pwr i) t u)]
    refine RPrv.have' _ (Nat.le_trans (joinOrderSize R) (by omega))
      ((joinOrder cw j v).mono (by omega)) (.andE (.head _) (.andE (.tail _ (.head _)) ?_))
    exact (pullWO (toLevel (pwr i) t u) w (.tail _ (.head _))).mono (by omega)

private def pickable (R : Rule (cell t)) (F : Prog t (i::g)) (B : V h (book (cell t))) (ρ : Ren g h) :=
  (High.allowed (Guard.carrier (guards R) i) (.z : V (i::h) i)).conj
    (eligible F (whole (.s B)) (thenR ρ (wk i)) .z)

private theorem pickableAt (R : Rule (cell t)) (F : Prog t (i::g))
    (B : V h (book (cell t))) (ρ : Ren g h) (x : V h i) :
    (pickable R F B ρ).atV x =
      (High.allowed (Guard.carrier (guards R) i) x).conj (eligible F (whole B) ρ x) := by
  simp only [pickable,Form.atV,Form.ren,High.allowedRen,eligibleRen]; rfl

private theorem pickableUp (R : Rule (cell t)) (F : Prog t (i::g))
    (B : V h (book (cell t))) (ρ : Ren g h) :
    (pickable R F B ρ).ren (keepArg i i) = pickable R F (.s B) (thenR ρ (wk i)) := by
  simp only [pickable,Form.ren,High.allowedRen,eligibleRen]; rfl

private theorem rankMin (F : Prog t (i::g)) (ρ : Ren g h) (u : typeSlot i ≤ typeSlot t)
    (w : scale R+amount F+high h+20*h.length+2000 ≤ M) (j : joined R B ∈ Γ) (v : valid R B ∈ Γ) :
    RPrv M P (100*scale R+6*h.length+6100) Γ (minimum (pickable R F B ρ) (High.order (ranker R i u))) := by
  have s := rankScale R u
  have v₁ : sz (High.wo (g:=h) (Guard.carrier (guards R) i) (ranker R i u)) ≤ M := by
    refine Nat.le_trans (High.woSize _ _) ?_
    unfold High.scale High.limit at s; omega
  let G := eligible F (whole (.s B)) (thenR ρ (wk i)) .z
  have v₂ : sz G ≤ amount F+2 := eligibleSize _ _ _ _
  refine RPrv.have' _ v₁ ((rankWO u (by omega) j v).mono (by omega)) ?_
  exact (High.manyMin _ _ G (by omega) (.head _)).mono (by omega)

private theorem minSize (F : Prog t (i::g)) (ρ : Ren g h) (R : Rule (cell t)) (B : V h (book (cell t)))
    (u : typeSlot i ≤ typeSlot t) (w : scale R+amount F+1000 ≤ M) :
    sz (minimum (pickable R F B ρ) (High.order (ranker R i u))) ≤ M := by
  have s := rankScale R u
  have := eligibleSize F (whole (.s B)) (thenR ρ (wk i)) .z
  refine Nat.le_trans (minBound _ _) ?_
  simp only [pickable,High.allowed,High.order,binary,sz,sz_ren]
  unfold High.scale High.limit at s; omega

private theorem emitChoice (a : eligible F S ρ x ∈ Γ) (b : wins F S ρ x ∈ Γ) :
    RPrv M P 10 Γ (ready (bind F) S ρ) := by
  have bu := more_mem (cell t) b
  rw [Form.up,winsRen] at bu
  refine RPrv.andE a (RPrv.exE (.tail _ (.head _)) (RPrv.exHere (RPrv.exI (.s x) ?_)))
  rw [bindAt]
  simp only [ready,more,List.map_cons,Form.up,View.permitRen,afterPut]
  exact .andI (.hyp (.tail _ (.head _))) (.andI (.hyp (.head _)) (.hyp (.tail _ (.tail _ (.tail _ bu)))))

/- Transfer only in the directions used by minimization: permitted
   arguments are in the guard. A comparison gives a local win. -/
private theorem asAllowed (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ)
    (a : (whole B).permit x ∈ Γ) :
    RPrv M P 201 Γ (High.allowed (Guard.carrier (guards R) i) x) := by
  have s : sz (Guard.carrier (guards R) i) ≤ scale R := by
    cases i with
    | n => exact Nat.zero_le _
    | pwr i => exact guardsSize R i
  refine RPrv.have' _ ?_ (permitFinal x w j) (.iff1 (.head _) (.hyp (.tail _ a)))
  have := (whole B).permitSize x
  rw [sz_iff,High.allowed,sz_ren]; unfold scale at s w; omega

private theorem asCmp {Δ : Hyps (i::i::h)} {U : V (i::i::h) (book (cell t))}
    (u : typeSlot i ≤ typeSlot t) (w : scale R+1000 ≤ M) (j : joined R U ∈ Δ)
    (o : High.order (ranker R i u) ∈ Δ) : RPrv M P 35 Δ ((whole U).cmp (.s .z) .z) := by
  cases i with
  | n => exact .hyp o
  | pwr i =>
    rw [ranker,compareHere] at o
    exact cmpFinalOfPrecedes _ _ _ w j o

private theorem winOfLeast {Δ : Hyps (i::h)} (u : typeSlot i ≤ typeSlot t)
    (w : scale R+1000 ≤ M) (j : joined R (.s B) ∈ Δ)
    (m : Form.all i (((pickable R F B ρ).ren (keepArg i i)).imp (High.order (ranker R i u))) ∈ Δ) :
    RPrv M P 220 Δ (wins F (whole (.s B)) (thenR ρ (wk i)) .z) := by
  have ju := more_mem i j
  rw [Form.up,joinedRen] at ju
  let Q := ((pickable R F B ρ).ren (keepArg i i)).imp (High.order (g:=h) (ranker R i u))
  refine RPrv.allI (RPrv.impI (RPrv.allE (a:=Q.ren (keepArg i i)) (.tail _ (more_mem i m)) .z ?_))
  rw [again]
  unfold Q
  rw [pickableUp]
  refine RPrv.impE (.head _) (.andI ?_ (.hyp (.tail _ (.head _)))) ?_
  · refine RPrv.andE (.tail _ (.head _)) ?_
    exact (asAllowed w (.tail _ (.tail _ (.tail _ (.tail _ ju)))) (.head _)).mono (by decide)
  · exact (asCmp u w (.tail _ (.tail _ (.tail _ ju))) (.head _)).mono (by decide)

private theorem emitLeast {Δ : Hyps (i::h)} (u : typeSlot i ≤ typeSlot t)
    (w : scale R+amount F+1000 ≤ M) (j : joined R (.s B) ∈ Δ)
    (m : Ordered.first (pickable R F B ρ) (High.order (ranker R i u)) ∈ Δ) :
    RPrv M P 230 Δ (ready (bind F) (whole (.s B)) (thenR ρ (wk i))) := by
  refine RPrv.andE m ?_
  refine RPrv.have' _ (Nat.le_trans (winsSize F (whole (.s B)) (thenR ρ (wk i)) .z) (by omega))
    ((winOfLeast u (by omega) (.tail _ (.tail _ j)) (.tail _ (.head _))).mono (by decide)) ?_
  refine RPrv.andE (.tail _ (.head _)) ?_
  exact (emitChoice (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))).mono (by decide)

theorem bindReady (F : Prog t (i::g)) (ρ : Ren g h) (x : V h i) (u : typeSlot i ≤ typeSlot t)
    (w : scale R+amount F+high h+20*h.length+2000 ≤ M) (j : joined R B ∈ Γ) (v : valid R B ∈ Γ)
    (a : (whole B).permit x ∈ Γ) (b : ready F (whole B) (put ρ x) ∈ Γ) :
    RPrv M P (2000*scale R+100*h.length+20000) Γ (ready (bind F) (whole B) ρ) := by
  refine RPrv.have' _ (minSize F ρ R B u (by omega)) ((rankMin F ρ u w j v).mono (by omega)) ?_
  refine RPrv.impE (.head _) (.exI x ?_) (RPrv.exE (.head _) ?_)
  · rw [pickableAt]
    exact .andI ((asAllowed (by omega) (.tail _ j) (.tail _ a)).mono (by omega))
      (.andI (.hyp (.tail _ a)) (.hyp (.tail _ b)))
  · have ju := more_mem i j
    rw [Form.up,joinedRen] at ju
    rw [Form.up,readyRen]
    exact (emitLeast u (by omega) (.tail _ (.tail _ (.tail _ ju))) (.head _)).mono (by omega)

#print axioms bindReady
end FiniteTypes.Birth
