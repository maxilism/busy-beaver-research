-- maxilism | CC BY 4.0 for original contributions
import Alphabet
import LexAppend

set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {s t i : Lev} {M P d : Nat} {Γ : Hyps g}

def binary (a : Form (s::t::g)) (ρ : Ren g h) := a.ren (lift s (lift t ρ))

def indexed (a : Form (t::t::n::g)) : Form (n::t::t::g) :=
  a.ren (put (put (put (thenR (wk t) (thenR (wk t) (wk n))) .z) (.s (.s .z))) (.s .z))

theorem letterRen (C : Form (t::pwr i::g)) (T : Form (t::t::g)) (ρ : Ren g h) :
    binary (byLetter C T) ρ = byLetter (binary C ρ) (binary T ρ) := by
  simp only [binary,byLetter,Form.ren,allRen,impRen,ren_ren]
  congr 2
  · apply ren_ext
    intro k x
    cases x with
    | z => rfl
    | s x => cases x <;> rfl
  · congr 2 <;> apply ren_ext <;> intro k x <;>
      cases x with
      | z => rfl
      | s x => cases x with
        | z => rfl
        | s x => cases x <;> rfl

theorem changeIndex (a : Form (pwr i::pwr i::n::t::g)) (ρ : Ren g h) :
    turn (moved (indexed a) ρ) = binary a (lift n (lift t ρ)) := by
  unfold turn moved indexed binary
  rw [ren_ren,ren_ren]
  apply ren_ext
  intro k x
  cases x with
  | z => rfl
  | s x => cases x with
    | z => rfl
    | s x => cases x <;> rfl

theorem setIndex (a : Form (pwr i::pwr i::n::t::g)) (ρ : Ren g h) (j : VN (t::h)) :
    predAt j (moved (indexed a) ρ) = binary a (put (lift t ρ) j) := by
  unfold predAt Form.atV moved indexed binary
  rw [ren_ren,ren_ren]
  apply ren_ext
  intro k x
  cases x with
  | z => rfl
  | s x => cases x with
    | z => rfl
    | s x => cases x <;> rfl

theorem allLetterTrans (C : Form (t::pwr i::n::g)) (T : Form (t::t::n::g))
    (w : max (typeSlot t) (sz T) + 16 ≤ M)
    (p : RPrv M P d (more n Γ) (transitive T)) :
    RPrv M P (max d 34 + 3) Γ (.all n (transitive (byLetter C T))) := by
  apply RPrv.allI
  have h : sz (transitive T) ≤ M := by
    simp only [transitive,across,sz_all,sz_imp,sz_up,sz_ren]; omega
  refine RPrv.have' _ h (p.mono (by omega)) ?_
  exact (letterTrans C T (.head _) (by omega)).mono (by omega)

theorem subsetCover (A F : Form (pwr i::g)) (L : Form (pwr i::pwr i::g))
    (C : Form (t::pwr i::g)) (cv : covered A C ∈ Γ) :
    RPrv M P 9 Γ (covered (first (A.conj F) L) C) := by
  apply RPrv.allI
  apply RPrv.impI
  refine RPrv.allE (a:=(A.imp (.ex t C)).ren (keepArg (pwr i) (pwr i)))
    (.tail _ (more_mem (pwr i) cv)) .z ?_
  rw [again]
  refine RPrv.mp (.head _) ?_
  refine RPrv.andE (a:=A.conj F) (b:=.all (pwr i) (beats (A.conj F) L))
    (.tail _ (.head _)) ?_
  exact RPrv.andE (.head _) (.hyp (.head _))

abbrev slot : Ren (n::t::g) (t::n::n::g) := put (lift t twice) pos
abbrev every : Ren (n::t::g) (n::t::n::n::g) := lift n (lift t twice)

def image (u : Le n t) (x : VN g) (A : Form (word t::t::g))
    (C : Form (t::word t::n::t::g)) (T : Form (t::t::n::t::g)) :=
  cutAt (contenders u x A (indexed (byLetter C T))) (binary C slot)

theorem letterSize (C : Form (t::pwr i::g)) (T : Form (t::t::g)) :
    sz (byLetter C T) ≤ max (typeSlot t) (max (sz C) (sz T)) + 8 := by
  simp only [byLetter,sz,sz_all,sz_imp,sz_ren]; omega

/-- To collect the extended graph it suffices that positions are covered,
    agreement separates valid words, and the alphabet is transitive and
    has a minimum for one particular definable image. -/
theorem coordinateAppend (u : Le n t) (x m : VN g) (A : Form (word t::t::g))
    (C : Form (t::word t::n::t::g)) (T : Form (t::t::n::t::g))
    (lo : high g ≤ 3)
    (w : max (max (sz A) (7*typeSlot t+31)) (max (sz C) (sz T)) + 60 ≤ M)
    (tr : RPrv M P d (more n (stage t Γ)) (transitive (binary T every)))
    (sep : RPrv M P d (more t Γ) (separates A (indexed (byLetter C T)) (.s m)))
    (cv : RPrv M P d (stage t Γ) (covered (shift A twice) (binary C slot)))
    (mn : RPrv M P d (stage t Γ) (minimum (image u x A C T) (binary T slot))) :
    RPrv M P (max (max (max d 34 + 3) 45 + 7) (2*(7*typeSlot t+31)+41)+5)
      Γ (.all t (total A (extend u (.s x) .z))) := by
  refine lexAppend (d:=max d 34 + 3) u x m A (indexed (byLetter C T)) (binary C slot)
    (binary T slot) lo ?_ ?_ ?_ (sep.mono (by omega)) ?_ (mn.mono (by omega))
  · have h := letterSize C T
    simp only [indexed,binary,sz_ren]; omega
  · rw [setIndex,letterRen]
  · rw [changeIndex,letterRen]
    refine allLetterTrans _ _ ?_ tr
    simp only [binary,sz_ren]; omega
  · have h : sz (covered (shift A twice) (binary C slot)) ≤ M := by
      simp only [covered,shift,binary,sz_all,sz_imp,sz,sz_ren,cell,typeSlot]; omega
    refine RPrv.have' _ h (cv.mono (by omega)) ?_
    let F := shift (hasSet (extend u (.s x : VN (t::g)) .z)).neg twice
    refine (subsetCover (shift A twice) F _ (binary C slot) (.head _)).mono (by omega)

#print axioms coordinateAppend
end FiniteTypes.Ordered
