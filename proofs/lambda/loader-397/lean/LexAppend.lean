-- maxilism | CC BY 4.0 for original contributions
import Word
import Lex

set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {t i : Lev} {M P d : Nat} {Γ : Hyps g}

def predAt (j : VN g) (D : Form (n::pwr i::pwr i::g)) :=
  D.atV (.s (.s j))

def moved (D : Form (n::pwr i::pwr i::t::g)) (ρ : Ren g h) :=
  D.ren (lift n (lift (pwr i) (lift (pwr i) (lift t ρ))))

def family (A : Form (pwr i::t::g)) (D : Form (n::pwr i::pwr i::t::g)) :=
  lex (shift A (wk n)) (moved D (wk n)) (.s .z)

theorem familyAt (A : Form (pwr i::t::g)) (D : Form (n::pwr i::pwr i::t::g))
    (ρ : Ren (n::g) h) (σ : Ren g h) (e : ∀ {k} (v : V g k), ρ (.s v) = σ v) :
    orders (family A D) ρ = lex (shift A σ) (moved D σ) (.s (ρ .z)) := by
  let w := pwr i
  let τ : Ren (w::w::t::n::g) (w::w::t::h) := lift w (lift w (lift t ρ))
  let X := shift A (wk n)
  let Z := moved D (wk n)
  have a : (X.up w).ren τ = (shift A σ).up w := by
    unfold Form.up X shift
    rw [ren_ren,ren_ren,ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => exact congrArg V.s (congrArg V.s (congrArg V.s (e v)))
  have b : (X.ren (keepArg w w)).ren τ = (shift A σ).ren (keepArg w w) := by
    unfold X shift
    rw [ren_ren,ren_ren,ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => exact congrArg V.s (congrArg V.s (congrArg V.s (e v)))
  have c : Z.ren (lift n τ) = moved D σ := by
    unfold Z moved
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => cases v with
        | z => rfl
        | s v => cases v with
          | z => rfl
          | s v => exact congrArg V.s (congrArg V.s (congrArg V.s (congrArg V.s (e v))))
  have f : (rev Z).ren (lift n τ) = rev (moved D σ) := by
    rw [← c]
    unfold rev
    apply ren_two
    intro j v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => cases v <;> rfl
  change (lex X Z (.s .z)).ren τ = _
  simp only [lex,Form.ren,raceRen,c,f]
  rw [a,b]
  rfl

theorem familyEnd (A : Form (pwr i::t::g)) (D : Form (n::pwr i::pwr i::t::g)) (x : VN g) :
    orders (family A D) (plug x) = lex A D (.s x) := by
  rw [familyAt A D (plug x) idR (by intros; rfl)]
  have a : shift A idR = A := by
    apply Form.ident
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have b : moved D idR = D := by
    apply Form.ident
    intro j v
    cases v with
    | z => rfl
    | s v => cases v with
      | z => rfl
      | s v => cases v with
        | z => rfl
        | s v => cases v <;> rfl
  rw [a,b]
  rfl

theorem lexPair (A : Form (pwr i::g)) (D : Form (n::pwr i::pwr i::g)) (m : VN g)
    (w : max (max (sz A) (sz D)) (typeSlot (pwr i)) + 25 ≤ M)
    (e : RPrv M P d Γ (separates A D m)) :
    RPrv M P (max d 38 + 1) Γ (antisymmetric (lex A D m)) := by
  have h : sz (separates A D m) ≤ M := by
    simp only [separates,upto,rev,ltN,sz_same,sz_all,sz_imp,sz_up,sz_ren,sz,typeSlot] at *
    omega
  exact RPrv.have' _ h (e.mono (by omega)) ((lexAnti _ _ _ (by omega) (.head _)).mono (by omega))

theorem lexMove (A F : Form (pwr i::g)) (D : Form (n::pwr i::pwr i::g)) (j m : VN g)
    (C : Form (t::pwr i::g)) (T : Form (t::t::g)) (s : succF j m ∈ Γ)
    (w : max (max (typeSlot (pwr i)) (typeSlot t))
      (max (max (sz (A.conj F)) (sz D)) (max (sz C) (sz T))) + 37 ≤ M)
    (eq : predAt j D = byLetter C T)
    (tr : RPrv M P d Γ (.all n (transitive (turn D))))
    (cv : RPrv M P d Γ (covered (first (A.conj F) (lex A D j)) C))
    (mn : RPrv M P d Γ (minimum (cutAt (first (A.conj F) (lex A D j)) C) T)) :
    Step M P (max d 45 + 1) Γ (A.conj F) (lex A D j) (lex A D m) C T := by
  have h : sz A ≤ sz (A.conj F) := by simp only [sz]; omega
  constructor
  · have u := lexSize A D j
    have v := lexSize A D m
    unfold scale; omega
  · have l : sz (Form.all n (transitive (turn D))) ≤ M := by
      simp only [transitive,across,turn,sz_all,sz_imp,sz_ren,sz_up,typeSlot] at *
      omega
    refine RPrv.have' _ l (tr.mono (by omega)) ?_
    exact (lexTrans A D j (by omega) (.head _)).mono (by omega)
  · rw [← eq]
    exact (lexStep A D j m s (by omega)).mono (by omega)
  · exact cv.mono (by omega)
  · exact mn.mono (by omega)

abbrev twice : Ren g (n::n::g) := thenR (wk n) (wk n)
abbrev pos : VN (t::n::n::g) := .s (.s .z)
def contenders (u : Le n t) (x : VN g) (A : Form (word t::t::g))
    (D : Form (n::word t::word t::t::g)) :=
  first (shift (failures u x A) twice) (lex (shift A twice) (moved D twice) pos)

theorem lexAppend (u : Le n t) (x m : VN g) (A : Form (word t::t::g))
    (D : Form (n::word t::word t::t::g))
    (C : Form (t::word t::t::n::n::g)) (T : Form (t::t::t::n::n::g))
    (lo : high g ≤ 3)
    (w : max (max (sz A) (sz D)) (max (7*typeSlot t+31) (max (sz C) (sz T))) + 52 ≤ M)
    (eq : predAt pos (moved D twice) = byLetter C T)
    (tr : RPrv M P d (stage t Γ) (.all n (transitive (turn (moved D twice)))))
    (sep : RPrv M P d (more t Γ) (separates A D (.s m)))
    (cv : RPrv M P d (stage t Γ) (covered (contenders u x A D) C))
    (mn : RPrv M P d (stage t Γ) (minimum (cutAt (contenders u x A D) C) T)) :
    RPrv M P (max (max d 45 + 7) (2*(7*typeSlot t+31)+41)+5)
      Γ (.all t (total A (extend u (.s x) .z))) := by
  let F := (hasSet (extend u (.s x : VN (t::g)) .z)).neg
  have z : sz F ≤ (7*typeSlot t+31)+9 := by
    have b := extendSize u (.s x : VN (t::g)) .z
    simp only [F,hasSet,sz,sz_setDef,cell,typeSlot]; omega
  refine (wordAppend (d:=max d 45 + 1) u x m A (family A D) C T lo ?_ ?_ ?_ ?_).mono (by omega)
  · have b := lexSize (shift A (wk n)) (moved D (wk n)) (.s .z)
    simp only [family,shift,moved,sz_ren] at b ⊢
    omega
  · rw [familyEnd]
    refine (lexPair A D (.s m) ?_ sep).mono (by omega)
    simp only [cell,typeSlot]; omega
  · exact (lexZero (shift A (wk n)) (shift F (wk n)) (moved D (wk n))
      (.s .z) (.head _)).mono (by omega)
  · rw [familyAt A D (wk n) twice (by intros; rfl),
        familyAt A D (keepArg n n) twice (by intros; rfl)]
    refine lexMove (shift A twice) (shift F twice) (moved D twice) pos (.s .z)
      C T (.head _) ?_ eq tr cv mn
    simp only [shift,moved,sz,sz_ren,cell,typeSlot]; omega

#print axioms lexAppend
end FiniteTypes.Ordered
