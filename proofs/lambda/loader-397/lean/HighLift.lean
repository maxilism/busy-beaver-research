-- maxilism | CC BY 4.0 for original contributions
import HighAppend
import HighShortlex
import HighBase

/- Lift a closed alphabet to the class of all its finite words. All
   statements remain formulas in the restricted finite-type calculus. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g}
variable {S : Form [t]} {T : Form [t,t]}

def good (S : Form [t]) (T : Form [t,t]) : Form g :=
  (inhabited S).conj ((transitive (order T)).conj ((anti (order T)).conj (wo S T)))

def appendLaw (S : Form [t]) : Form g :=
  .all n (.all n ((succF (.s .z) .z).imp (closedUnderAppend S (.s .z) .z)))

theorem nextScale (S : Form [t]) (T : Form [t,t]) :
    scale (anyWords S) (shortlex S T) ≤ scale S T+52 := by
  have a := anyWordsSize (g:=[]) S
  have b := shortlexSize (g:=[]) S T
  have c := slotBound S T
  have l : limit S ≤ scale S T := Nat.le_max_left _ _
  change max (max (sz (anyWords (g:=[]) S)) (7*typeSlot (word t)+100))
    (sz (shortlex (g:=[]) S T)) ≤ _
  simp only [typeSlot]; omega

theorem goodSize (S : Form [t]) (T : Form [t,t]) :
    sz (good (g:=g) S T) ≤ scale S T+23 := by
  have a := inhabitedSize (g:=g) S
  have b := transSize (order (g:=g) T)
  have c := antiSize (order (g:=g) T)
  have d := woSize (g:=g) S T
  have h : sz (order (g:=g) T) = sz T := sz_ren _ _
  simp only [good,sz]
  unfold scale limit at *
  omega

theorem appendSize (S : Form [t]) : sz (appendLaw (g:=g) S) ≤ limit S+69 := by
  have a := closeSize S (.s .z : VN (n::n::g)) .z
  simp only [appendLaw,sz_all,sz_imp,succF,sz,typeSlot]
  omega

theorem wordInhabited (S : Form [t]) (e : inhabited S ∈ Γ) (w : limit S + 40 ≤ M) :
    RPrv M P 34 Γ (inhabited (anyWords S)) := by
  refine RPrv.number .zero (fun r => r .z = 0) (Nat.zero_le _)
    (fun _ => ⟨0,Nat.le_refl _,rfl⟩) ?_
  have h := more_mem n e
  unfold Form.up at h ⊢
  rw [inhabitedRen] at h ⊢
  have l : sz (Form.ex (word t) (words S (.z : VN (n::g)))) ≤ M := by
    have a : sz (words S (.z : VN (n::g))) ≤ limit S+27 := graphSize _ _ _
    have b : 7*typeSlot t+100 ≤ limit S := Nat.le_max_right _ _
    simp only [sz,typeSlot]; omega
  refine RPrv.have' _ l ((emptyWord S .z w (.head _) (.tail _ h)).mono (by decide)) ?_
  refine RPrv.exE (.head _) (RPrv.exHere ?_)
  unfold allowed
  rw [anyWordsAt]
  refine RPrv.exI (.s .z) ?_
  rw [lengthsAt]
  exact RPrv.hyp (.head _)

theorem wordWO (S : Form [t]) (T : Form [t,t]) :
    wo (g:=g) (anyWords S) (shortlex S T) = allMin (anyWords S) (shortlex S T) := by
  let k := word t
  have a : allowed (anyWords S) (.z : V (k::pwr k::g) k) = anyWords S := by
    unfold allowed
    rw [anyWordsAt]; rfl
  unfold wo allMin members order
  rw [a,shortlexRen,shortlexRen]
  change Form.all (pwr k) _ = Form.all (pwr k) (minimum
    (((anyWords S).ren (lift k (wk (pwr k)))).conj (.mem (.s .z) .z)) (shortlex S T))
  rw [anyWordsRen]

theorem OrderedOn.liftWords (o : OrderedOn Γ S T) (e : inhabited S ∈ Γ)
    (lo : high g ≤ 3) (w : scale S T+205 ≤ M) :
    RPrv M P (100*typeSlot t+2*limit S+753) Γ (good (anyWords S) (shortlex S T)) := by
  have b : limit S ≤ scale S T := Nat.le_max_left _ _
  unfold good order
  rw [shortlexRen,wordWO]
  exact RPrv.andI ((wordInhabited S e (by omega)).mono (by omega))
    (RPrv.andI ((o.shortChain (by omega)).mono (by omega))
      (RPrv.andI (o.shortAnti (by omega)) ((o.allWordMin lo w).mono (by omega))))

theorem OrderedOn.law (o : OrderedOn Γ S T) (lo : high g ≤ 3) (w : scale S T+100 ≤ M) :
    RPrv M P (cost S+7) Γ (appendLaw S) := by
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  exact (((o.up n).up n).add _).append _ _ (by simp [high,typeSlot,lo]) w (.head _)

theorem useGood {c : Form g} (a : good S T ∈ Γ)
    (r : ∀ {Δ : Hyps g}, OrderedOn Δ S T → inhabited S ∈ Δ → RPrv M P d Δ c) :
    RPrv M P (d+3) Γ c := by
  unfold good at a
  refine RPrv.andE a (RPrv.andE (.tail _ (.head _)) (RPrv.andE (.tail _ (.head _)) ?_))
  exact r ⟨.tail _ (.tail _ (.head _)),.head _,.tail _ (.head _)⟩
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

#print axioms OrderedOn.liftWords
#print axioms OrderedOn.law
end FiniteTypes.Ordered.High
