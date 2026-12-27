-- maxilism | CC BY 4.0 for original contributions
import HighLength
import NatLetters

/- Variable-length words are compared first by the length their
   graph admits. A tie recovers either length on the other graph. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}

def lengths (S : Form [t]) (p : V g (word t)) : Form (n::g) := graph S (.s p) .z
def anyWords (S : Form [t]) : Form (word t::g) := .ex n (lengths S .z)
def shorter (S : Form [t]) : Form (word t::word t::g) := byLetter (lengths S .z) natOrder

theorem lengthsRen (S : Form [t]) (p : V g (word t)) (ρ : Ren g h) :
    (lengths S p).ren (lift n ρ) = lengths S (ρ p) := by
  simp only [lengths,graphRen]; rfl

theorem lengthsAt (S : Form [t]) (p : V g (word t)) (m : VN g) :
    (lengths S p).atV m = graph S p m := by
  simp only [lengths,Form.atV,graphRen]; rfl

theorem anyWordsRen (S : Form [t]) (ρ : Ren g h) :
    (anyWords S).ren (lift (word t) ρ) = anyWords S := by
  simp only [anyWords,Form.ren,lengthsRen]; rfl

theorem anyWordsAt (S : Form [t]) (ρ : Ren g h) (p : V h (word t)) :
    (anyWords S).ren (put ρ p) = .ex n (lengths S p) := by
  simp only [anyWords,Form.ren,lengthsRen]; rfl

theorem shorterRen (S : Form [t]) (ρ : Ren g h) :
    binary (shorter S) ρ = shorter S := by
  unfold shorter
  rw [letterRen]
  simp only [binary,lengthsRen]; rfl

theorem shorterAt (S : Form [t]) (ρ : Ren g h) (p q : V h (word t)) :
    (shorter S).ren (put (put ρ p) q) =
      dominates (lengths S p) (lengths S q) natOrder := by
  unfold shorter
  rw [letterAt,lengthsRen,lengthsRen]; rfl

theorem lengthsSize (S : Form [t]) (p : V g (word t)) :
    sz (lengths S p) ≤ limit S + 27 := graphSize _ _ _

theorem anyWordsSize (S : Form [t]) : sz (anyWords (g:=g) S) ≤ limit S + 40 := by
  have r := lengthsSize S (.z : V (word t::g) (word t))
  simp only [anyWords,sz,typeSlot]; omega

theorem shorterSize (S : Form [t]) : sz (shorter (g:=g) S) ≤ limit S + 40 := by
  have r := lengthsSize S (.z : V (word t::g) (word t))
  refine Nat.le_trans (letterSize _ _) ?_
  simp only [natOrder,leN,sz,typeSlot]; omega

theorem antiNat : RPrv M P 7 Γ (anti natOrder) := by
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  refine RPrv.andE (.head _) ?_
  exact .arith fun _ r => Nat.le_antisymm (r _ (.tail _ (.head _))) (r _ (.head _))

theorem lengthsSingle (S : Form [t]) (p : V g (word t)) (w : limit S + 40 ≤ M) :
    RPrv M P (100*typeSlot t+368) Γ (single (lengths S p)) := by
  unfold single lengths Form.up
  rw [graphRen,graphRen]
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  exact uniqueLength (p:=.s (.s p)) (m:=.s .z) (k:=.z) w (.tail _ (.head _)) (.head _)

variable {S : Form [t]} {p q : V g (word t)} {m : VN g}

theorem tiedLength (w : limit S + 40 ≤ M) (a : graph S p m ∈ Γ)
    (e : dominates (lengths S p) (lengths S q) natOrder ∈ Γ)
    (f : dominates (lengths S q) (lengths S p) natOrder ∈ Γ) :
    RPrv M P (100*typeSlot t + 2*limit S + 500) Γ (graph S q m) := by
  have r : sz (anti (natOrder (g:=g))) ≤ M := by
    refine Nat.le_trans (antiSize _) ?_
    simp only [natOrder,leN,sz,typeSlot]; omega
  have s : sz (single (lengths S p)) ≤ M := by
    have u := lengthsSize S p
    simp only [single,sz_all,sz_imp,sz_up,sz_ren,Eqv,eqF,typeSlot,sz]; omega
  refine RPrv.have' _ r (antiNat.mono (by omega)) ?_
  refine RPrv.have' _ s ((lengthsSingle S p w).mono (by omega)) ?_
  rw [← lengthsAt S q m]
  rw [← lengthsAt S p m] at a
  refine (transferValue (lengths S p) (lengths S q) natOrder m
    (by simp only [typeSlot]; omega) (.tail _ (.head _)) (.tail _ (.tail _ e))
    (.tail _ (.tail _ f)) (.head _) (.tail _ (.tail _ a))).mono ?_
  have b := lengthsSize S q; omega

#print axioms tiedLength
end FiniteTypes.Ordered.High
