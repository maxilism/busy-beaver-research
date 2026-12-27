-- maxilism | CC BY 4.0 for original contributions
import HighTower

/- The parameter is bound inside the exceptional class. Only the
   remaining context has to fit the type of the alphabet. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {k t : Lev} {M P : Nat} {Γ : Hyps g}

def parametric (S : Form [t]) (T : Form [t,t]) (F : Form (t::k::g)) : Form g :=
  .all k (minimum ((allowed S .z).conj F) (order T))

theorem parametricSize (S : Form [t]) (T : Form [t,t]) (F : Form (t::k::g)) :
    sz (parametric S T F) ≤ max (scale S T) (max (typeSlot k) (sz F)) + 16 := by
  have h := minBound ((allowed S (.z : V (t::k::g) t)).conj F) (order T)
  simp only [parametric,scale,limit,sz_all,allowed,order,binary,sz,sz_ren] at h ⊢
  omega

theorem parameterMin (S : Form [t]) (T : Form [t,t]) (F : Form (t::k::g))
    (lo : high g ≤ typeSlot t)
    (w : max (scale S T) (max (typeSlot k) (sz F)) + 64 ≤ M) (u : wo S T ∈ Γ) :
    RPrv M P 86 Γ (parametric S T F) := by
  let A := allowed S (.z : V (t::g) t)
  let L := order (g:=g) T
  let X := A.conj (exceptions A L F)
  have a : sz A = sz S := sz_ren _ _
  have b : sz L = sz T := sz_ren _ _
  have c : typeSlot t ≤ scale S T := by have := slotBound S T; omega
  have d : sz S ≤ scale S T := Nat.le_trans (show sz S ≤ limit S from Nat.le_max_left _ _)
    (Nat.le_max_left _ _)
  have e : sz T ≤ scale S T := Nat.le_max_right _ _
  have x : sz X ≤ max (scale S T) (max (typeSlot k) (sz F)) + 14 := by
    have r := exceptionsSize A L F
    simp only [X,sz]; omega
  have h : RPrv M P 5 Γ (.all t (X.imp (allowed S .z))) := by
    apply RPrv.allI
    apply RPrv.impI
    exact RPrv.andE (a:=A) (b:=exceptions A L F) (.head _) (.hyp (.head _))
  have f := woMin S T X lo (by omega) u h
  refine RPrv.have' _ (Nat.le_trans (minBound X L) (by omega)) f ?_
  have eq : A.ren (keepArg t k) = allowed S .z := by unfold A; rw [allowedRen]; rfl
  have eq' : binary L (wk k) = order T := orderRen T _
  unfold parametric
  rw [← eq,← eq']
  exact (fromPredicate A L F (by omega) (.head _)).mono (by decide)

def budget (j : Nat) (F : Form [level j,k]) :=
  max (326+52*j) (max (typeSlot k) (sz F) + 64)

theorem towerParamBound (j : Nat) (F : Form [level j,k]) (h : budget j F ≤ M) :
    RTree (wid M) 0 (904+404*j)
      [(parametric (alphabet j) (comparison j) F).neg] := by
  let S := alphabet j
  let T := comparison j
  have a : scale S T ≤ 121+52*j := towerScale j
  have b : 326+52*j ≤ M := Nat.le_trans (Nat.le_max_left _ _) h
  have c : max (typeSlot k) (sz F)+64 ≤ M := Nat.le_trans (Nat.le_max_right _ _) h
  have v : RPrv M 0 (904+404*j) [] (parametric S T F) := by
    refine RPrv.mono (d:=900+404*j+4) ?_ (by omega)
    refine RPrv.have' _ (Nat.le_trans (goodSize S T) (by omega))
      ((towerGood j (by decide) b).mono (by omega)) (useGood (.head _) ?_)
    intro Δ o _
    exact (parameterMin S T F (Nat.zero_le _) (by omega) o.least).mono (by omega)
  exact v ⟨by omega, Nat.zero_le _, by simp⟩ (Nat.le_trans (parametricSize S T F) (by omega))

theorem towerParamTree (j : Nat) (F : Form [level j,k]) :
    RTree (wid (budget j F)) 0 (904+404*j)
      [(parametric (alphabet j) (comparison j) F).neg] :=
  towerParamBound j F (Nat.le_refl _)

#print axioms parameterMin
#print axioms towerParamTree
end FiniteTypes.Ordered.High
