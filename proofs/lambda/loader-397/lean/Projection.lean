-- maxilism | CC BY 4.0 for original contributions
import Instances

/- Minimize a coordinate on an arbitrary class of existing objects.
   The image is an existential formula, never a new set. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {i s : Lev} {M P d : Nat} {Γ : Hyps h}

def covered (F : Form (pwr i::g)) (C : Form (s::pwr i::g)) :=
  Form.all (pwr i) (F.imp (.ex s C))

def byLetter (C : Form (s::pwr i::g)) (T : Form (s::s::g)) : Form (pwr i::pwr i::g) :=
  .ex s ((C.ren (keepArg s (pwr i))).conj (.all s
    ((C.ren (lift s (thenR (lift (pwr i) (wk (pwr i))) (wk s)))).imp
      (T.ren (lift s (lift s (thenR (wk (pwr i)) (wk (pwr i)))))))))

theorem projected (F : Form (pwr i::g)) (C : Form (s::pwr i::g)) (ρ : Ren g h)
    (cv : (covered F C).ren ρ ∈ Γ) (ne : (Form.ex (pwr i) F).ren ρ ∈ Γ) :
    RPrv M P 9 Γ ((Form.ex s (cutAt F C)).ren ρ) := by
  let w := pwr i
  refine openEx F ρ ne ?_
  refine openAll (F.imp (.ex s C)) (above w ρ) .z (.tail _ (up₀ w cv)) ?_
  refine RPrv.impE (a:=F.ren (put (above w ρ) .z))
    (b:=(Form.ex s C).ren (put (above w ρ) .z)) (.head _) (.hyp (.tail _ (.head _))) ?_
  refine openEx C (put (above w ρ) .z) (.head _) ?_
  unfold Form.up
  rw [ren_ren,ren_ren]
  refine giveEx (cutAt F C) (above s (above w ρ)) .z ?_
  apply takePoint F C _ _ (.s .z)
  · exact .tail _ (up₁ s (.tail _ (.tail _ (.head _))))
  · unfold line
    have e : C.ren (put (put (above s (above w ρ)) (.s .z)) .z) =
        C.ren (put (above s (put (above w ρ) .z)) .z) := by
      apply ren_ext
      intro j v
      cases v with
      | z => rfl
      | s v => cases v <;> rfl
    rw [e]
    exact .head _

theorem bestLetter (F : Form (pwr i::g)) (C : Form (s::pwr i::g)) (T : Form (s::s::g))
    (ρ : Ren g h) (p q : V h (pwr i)) (u : V h s)
    (e : (first (cutAt F C) T).ren (put ρ u) ∈ Γ)
    (cp : line C ρ p u ∈ Γ) (fq : F.ren (put ρ q) ∈ Γ)
    (l : max (typeSlot i) (max (sz F) (sz C)) + 2 ≤ M) :
    RPrv M P 11 Γ ((byLetter C T).ren (put (put ρ p) q)) := by
  let w := pwr i
  let D := C.ren (lift s (thenR (lift w (wk w)) (wk s)))
  let E := T.ren (lift s (lift s (thenR (wk w) (wk w))))
  let σ : Ren (w::w::g) h := put (put ρ p) q
  refine giveEx ((C.ren (keepArg s w)).conj (.all s (D.imp E))) σ u ?_
  refine RPrv.andI (a:=(C.ren (keepArg s w)).ren (put σ u))
    (b:=(Form.all s (D.imp E)).ren (put σ u)) ?_ ?_
  · unfold σ
    rw [dropSlot]
    exact .hyp cp
  refine giveAll (D.imp E) (put σ u) ?_
  let τ : Ren (s::s::w::w::g) (s::h) := put (above s (put σ u)) .z
  refine RPrv.impI (a:=D.ren τ) (b:=E.ren τ) ?_
  have eqD : D.ren τ = line C (above s ρ) (.s q) .z := by
    unfold D line
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  have eqE : E.ren τ = T.ren (put (put (above s ρ) (.s u)) .z) := by
    unfold E
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  rw [eqD,eqE]
  refine RPrv.have' ((cutAt F C).ren (put (above s ρ) .z)) ?_ ?_ ?_
  · simp only [sz_ren,cutAt,sz,line,typeSlot]; omega
  · exact (takePoint F C _ _ (.s q) (.tail _ (up₁ s fq)) (.head _)).mono (by decide)
  · exact win _ _ _ _ _ (.tail _ (.tail _ (up₁ s e))) (.head _)

theorem liftWinner (F : Form (pwr i::g)) (C : Form (s::pwr i::g)) (T : Form (s::s::g))
    (ρ : Ren g h) (u : V h s) (e : (first (cutAt F C) T).ren (put ρ u) ∈ Γ)
    (l : max (typeSlot i) (max (sz F) (sz C)) + 2 ≤ M) :
    RPrv M P 20 Γ ((Form.ex (pwr i) (first F (byLetter C T))).ren ρ) := by
  let w := pwr i
  let X := cutAt F C
  refine RPrv.andE (a:=X.ren (put ρ u)) (b:=(Form.all s (beats X T)).ren (put ρ u)) e ?_
  have witness : ∀ {Δ : Hyps h}, X.ren (put ρ u) ∈ Δ →
      Form.ex w ((F.ren (lift w ρ)).conj (line C (above w ρ) .z (.s u))) ∈ Δ := by
    intro Δ x
    unfold X at x
    rw [cutRen] at x
    exact x
  refine RPrv.exE (witness (.head _)) ?_
  rw [top F ρ]
  refine RPrv.andE (.head _) ?_
  unfold Form.up
  rw [ren_ren]
  refine giveEx (first F (byLetter C T)) (above w ρ) .z ?_
  refine enterFirst F _ _ _ (.hyp (.head _)) ?_
  refine bestLetter F C T _ _ _ (.s (.s u)) ?_ ?_ (.head _) l
  · exact .tail _ (up₁ w (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (up₁ w e)))))))
  · unfold line
    exact .tail _ (up₂ w (.tail _ (.head _)))

/-- For each member of F there is a coordinate. Any least coordinate
    in its image is realized by a member that beats all the others. -/
theorem project (F : Form (pwr i::g)) (C : Form (s::pwr i::g)) (T : Form (s::s::g))
    {Δ : Hyps g} (cv : covered F C ∈ Δ) (mn : minimum (cutAt F C) T ∈ Δ)
    (l : max (typeSlot i) (max (sz F) (sz C)) + 2 ≤ M) :
    RPrv M P 25 Δ (minimum F (byLetter C T)) := by
  let X := cutAt F C
  apply RPrv.impI
  refine RPrv.impE (a:=Form.ex s X) (b:=.ex s (first X T)) (.tail _ mn) ?_ ?_
  · have a := projected (M:=M) (P:=P) F C idR
      (Γ:=Form.ex (pwr i) F::Δ) (by rw [renId]; exact .tail _ cv)
      (by rw [renId]; exact .head _)
    rw [renId] at a
    exact a.mono (by decide)
  · refine RPrv.exE (.head _) ?_
    have e : (first X T).ren (put (wk s) .z) = first X T :=
      Form.ident _ _ (by intro j v; cases v <;> rfl)
    rw [← e] -- only replace the hypothesis
    exact liftWinner F C T (wk s) .z (.head _) l

#print axioms project
end FiniteTypes.Ordered
