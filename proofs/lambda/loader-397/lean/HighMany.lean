-- maxilism | CC BY 4.0 for original contributions
import HighParameters

/- Eliminate one parameter at a time by taking the union of exceptional
   subclasses. Only the final, parameter-free class requires collection. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t k : Lev} {M P : Nat} {Γ : Hyps g} {Δ : Hyps h}

private def hit (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) :=
  Form.ex t (first ((A.ren (keepArg t k)).conj F) (binary L (wk k)))

private theorem exceptionForm (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) :
    exceptions A L F = Form.ex k
      ((F.ren (put (put (thenR (wk t) (wk k)) .z) (.s .z))).conj
        ((hit A L F).ren (keepArg k t)).neg) := rfl

private theorem liftDrop (A : Form (t::g)) (ρ : Ren g h) (k : Lev) :
    (A.ren (keepArg t k)).ren (lift t (lift k ρ)) = (A.ren (lift t ρ)).ren (keepArg t k) :=
  ren_two _ _ _ _ _ (by intro i v; cases v <;> rfl)

theorem exceptionsRen (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g))
    (ρ : Ren g h) :
    (exceptions A L F).ren (lift t ρ) = exceptions (A.ren (lift t ρ)) (binary L ρ)
      (binary F ρ) := by
  have x : (F.ren (put (put (thenR (wk t) (wk k)) .z) (.s .z))).ren (lift k (lift t ρ)) =
      (binary F ρ).ren (put (put (thenR (wk t) (wk k)) .z) (.s .z)) := by
    unfold binary
    apply ren_two
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have y : (binary L (wk k)).ren (lift t (lift t (lift k ρ))) = binary (binary L ρ) (wk k) := by
    unfold binary
    apply ren_two
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have z : (hit A L F).ren (lift k ρ) =
      hit (A.ren (lift t ρ)) (binary L ρ) (binary F ρ) := by
    simp only [hit,Form.ren,firstRen,liftDrop,y]
    rfl
  simp only [exceptionForm,Form.ren,x,liftDrop,z]

private theorem instantiate (S : Form [t]) (T : Form [t,t]) (F : Form (t::k::g))
    (ρ : Ren g h) (x : V h k) :
    (minimum ((allowed S .z).conj (binary F ρ)) (order T)).atV x =
      minimum ((allowed S .z).conj (F.ren (lift t (put ρ x)))) (order T) := by
  have e : (binary F ρ).ren (lift t (plug x)) = F.ren (lift t (put ρ x)) := by
    unfold binary
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have r : (order T).ren (lift t (lift t (plug x))) = order T := orderRen T (plug x)
  unfold Form.atV
  rw [minRen]
  simp only [Form.ren,allowedRen,e,r]
  rfl

private theorem along (S : Form [t]) (T : Form [t,t]) (F : Form (t::g)) (ρ : Ren g h)
    (w : max (scale S T) (max (high g) (sz F)) + 64 + 16*g.length ≤ M)
    (u : wo S T ∈ Δ) :
    RPrv M P (90+6*g.length) Δ (minimum ((allowed S .z).conj (F.ren (lift t ρ))) (order T)) := by
  have st : typeSlot t ≤ scale S T := by have := slotBound S T; omega
  have sa : sz S ≤ scale S T := Nat.le_trans (show sz S ≤ limit S from Nat.le_max_left _ _)
    (Nat.le_max_left _ _)
  have sl : sz T ≤ scale S T := Nat.le_max_right _ _
  induction g with
  | nil =>
    let X := (allowed S (.z : V (t::h) t)).conj (F.ren (lift t ρ))
    have low : Low (typeSlot t) X := by
      refine ⟨[],(allowed S .z).conj F,ρ,Nat.zero_le _,?_⟩
      simp only [Form.ren,allowedRen]; rfl
    have v : RPrv M P 5 Δ (.all t (X.imp (allowed S .z))) := by
      apply RPrv.allI
      apply RPrv.impI
      exact RPrv.andE (a:=allowed S .z) (b:=F.ren (lift t ρ)) (.head _) (.hyp (.head _))
    refine (woMinLow S T X low ?_ u v).mono (by decide)
    simp only [X,sz,allowed,sz_ren]
    omega
  | cons k g ih =>
    let σ : Ren g h := fun x => ρ (.s x)
    let Y := binary F σ
    let A := allowed S (.z : V (t::h) t)
    let L := order (g:=h) T
    let X := exceptions (allowed S .z) (order T) F
    have a : sz A = sz S := sz_ren _ _
    have b : sz L = sz T := sz_ren _ _
    have y : sz Y = sz F := sz_ren _ _
    simp only [high,List.length_cons] at w
    have x : sz X ≤ max (scale S T) (max (typeSlot k) (sz F)) + 13 := by
      have e := exceptionsSize (allowed S .z) (order T) F
      simp only [X,allowed,order,binary,sz_ren] at e ⊢
      omega
    have e : X.ren (lift t σ) = exceptions A L Y := by
      unfold X
      rw [exceptionsRen,allowedRen,orderRen]
      rfl
    have r := ih X σ (by omega)
    rw [e] at r
    have z : sz (exceptions A L Y) = sz X := by rw [← e,sz_ren]
    have c : sz (minimum (A.conj (exceptions A L Y)) L) ≤ M := by
      refine Nat.le_trans (minBound _ _) ?_
      rw [sz]
      omega
    have d : sz (parametric S T Y) ≤ M :=
      Nat.le_trans (parametricSize S T Y) (by omega)
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
    refine RPrv.have' (d:=90+6*g.length+5) _ c (r.mono (by omega)) ?_
    refine RPrv.have' (d:=90+6*g.length+4) _ d ?_ ?_
    · have i : A.ren (keepArg t k) = allowed S .z := by unfold A; rw [allowedRen]; rfl
      have j : binary L (wk k) = order T := orderRen T _
      unfold parametric
      rw [← i,← j]
      exact (fromPredicate A L Y (by omega) (.head _)).mono (by omega)
    · have i : F.ren (lift t ρ) = F.ren (lift t (put σ (ρ .z))) := by
        apply ren_ext
        intro j v
        cases v with
        | z => rfl
        | s v => cases v <;> rfl
      rw [i,← instantiate]
      exact RPrv.all (.head _) (ρ .z)

theorem manyMin (S : Form [t]) (T : Form [t,t]) (F : Form (t::g))
    (w : max (scale S T) (max (high g) (sz F)) + 64 + 16*g.length ≤ M)
    (u : wo S T ∈ Γ) :
    RPrv M P (90+6*g.length) Γ (minimum ((allowed S .z).conj F) (order T)) := by
  have e := along (P:=P) S T F idR w u
  have f : F.ren (lift t idR) = F := Form.ident _ _ (by intro i v; cases v <;> rfl)
  rwa [f] at e

#print axioms manyMin
end FiniteTypes.Ordered.High
