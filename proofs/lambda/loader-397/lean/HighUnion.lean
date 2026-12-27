-- maxilism | CC BY 4.0 for original contributions
import Coordinates

/- D5. A least point of the union of all counterexamples would already
   be least in the subclass witnessing that point. No order laws are used. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t k : Lev} {M P : Nat} {Γ : Hyps g} {Δ : Hyps h}

def members (A : Form (t::g)) :=
  (A.ren (keepArg t (pwr t))).conj (.mem (.s .z) .z)

def allMin (A : Form (t::g)) (L : Form (t::t::g)) :=
  Form.all (pwr t) (minimum (members A) (binary L (wk (pwr t))))

private def sub (A : Form (t::g)) (F : Form (t::k::g)) :=
  (A.ren (keepArg t k)).conj F

private def hasLeast (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) :=
  Form.ex t (first (sub A F) (binary L (wk k)))

private def witness (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) :=
  (F.ren (put (put (thenR (wk t) (wk k)) .z) (.s .z))).conj
    ((hasLeast A L F).ren (keepArg k t)).neg

/-- A parameter selects a subclass with this point and no least member. -/
def exceptions (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) :=
  Form.ex k (witness A L F)

private theorem leastSize (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) :
    sz (hasLeast A L F) + 1 ≤ max (max (max (sz A) (sz L)) (sz F)) (typeSlot t) + 10 := by
  have a := firstBound (sub A F) (binary L (wk k))
  simp only [sub,binary,sz_ren,hasLeast,sz] at a ⊢
  omega

theorem exceptionsSize (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) :
    sz (exceptions A L F) ≤ max (max (max (sz A) (sz L)) (sz F))
      (max (typeSlot t) (typeSlot k)) + 13 := by
  have a := leastSize A L F
  simp only [exceptions,witness,sz,sz_ren]
  omega

private theorem witnessAt (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g))
    (ρ : Ren g h) (x : V h t) (z : V h k) :
    (witness A L F).ren (put (put ρ x) z) =
      (F.ren (put (put ρ z) x)).conj ((hasLeast A L F).ren (put ρ z)).neg := by
  simp only [witness,Form.ren,dropSlot]
  rw [ren_ren]
  congr 1
  apply ren_ext
  intro i v
  cases v with
  | z => rfl
  | s v => cases v <;> rfl

private theorem enterCounter (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g))
    (ρ : Ren g h) (z : V h k) (x : V h t)
    (e : (sub A F).ren (put (put ρ z) x) ∈ Δ)
    (u : ((hasLeast A L F).ren (put ρ z)).neg ∈ Δ) :
    RPrv M P 4 Δ ((A.conj (exceptions A L F)).ren (put ρ x)) := by
  simp only [sub,Form.ren,dropSlot] at e
  refine RPrv.andE e ?_
  refine RPrv.andI (.hyp (.head _)) ?_
  refine giveEx (witness A L F) (put ρ x) z ?_
  rw [witnessAt]
  exact RPrv.andI (.hyp (.tail _ (.head _))) (.hyp (.tail _ (.tail _ u)))

private theorem liftHead {k j : Lev} (B : Form (k::j::g)) (ρ : Ren g h) (x : V h j) :
    B.ren (put (above k (put ρ x)) .z) = B.ren (put (put (above k ρ) (.s x)) .z) := by
  apply ren_ext
  intro i v
  cases v with
  | z => rfl
  | s v => cases v <;> rfl

private theorem leastIn (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g))
    (ρ : Ren g h) (z : V h k) (x : V h t)
    (w : sz (A.conj (exceptions A L F)) ≤ M)
    (m : (first (A.conj (exceptions A L F)) L).ren (put ρ x) ∈ Δ)
    (a : A.ren (put ρ x) ∈ Δ) (j : F.ren (put (put ρ z) x) ∈ Δ)
    (u : ((hasLeast A L F).ren (put ρ z)).neg ∈ Δ) :
    RPrv M P 11 Δ ((hasLeast A L F).ren (put ρ z)) := by
  refine giveEx (first (sub A F) (binary L (wk k))) (put ρ z) x ?_
  refine enterFirst (sub A F) (binary L (wk k)) (put ρ z) x ?_ ?_
  · simp only [sub,Form.ren,dropSlot]
    exact RPrv.andI (.hyp a) (.hyp j)
  have f : (binary L (wk k)).ren (put (put (above t (put ρ z)) (.s x)) .z) =
      L.ren (put (put (above t ρ) (.s x)) .z) := by
    unfold binary
    rw [ren_ren]
    apply ren_ext
    intro j v
    cases v with
    | z => rfl
    | s v => cases v <;> rfl
  rw [liftHead (sub A F),f]
  refine RPrv.have' ((A.conj (exceptions A L F)).ren (put (above t ρ) .z)) (by rwa [sz_ren]) ?_ ?_
  · refine enterCounter A L F _ (.s z) .z (.head _) ?_
    have b := more_mem t u
    change ((hasLeast A L F).ren (put ρ z) |>.up t).neg ∈ _ at b
    rw [under₁] at b
    exact .tail _ b
  · exact win _ _ _ _ _ (.tail _ (.tail _ (up₁ t m))) (.head _)

private theorem noFirst (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g)) (ρ : Ren g h)
    (x : V h t) (w : sz (A.conj (exceptions A L F)) ≤ M)
    (e : (first (A.conj (exceptions A L F)) L).ren (put ρ x) ∈ Δ) {c : Form h} :
    RPrv M P 15 Δ c := by
  let U := A.conj (exceptions A L F)
  refine RPrv.andE (a:=U.ren (put ρ x)) (b:=(Form.all t (beats U L)).ren (put ρ x)) e ?_
  refine RPrv.andE (a:=A.ren (put ρ x))
    (b:=(Form.ex k (witness A L F)).ren (put ρ x)) (.head _) ?_
  refine openEx (witness A L F) (put ρ x) (.tail _ (.head _)) ?_
  rw [liftHead (witness A L F)]
  rw [witnessAt]
  refine RPrv.andE (.head _) (RPrv.negE (.tail _ (.head _)) ?_)
  refine leastIn A L F _ .z (.s x) w ?_ ?_ (.head _) (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (up₁ k (.tail _ (.tail _ (.tail _ (.tail _ e)))))))
  · exact .tail _ (.tail _ (.tail _ (up₁ k (.head _))))

private theorem atParameter (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g))
    (ρ : Ren g h) (z : V h k)
    (w : max (max (max (sz A) (sz L)) (sz F)) (max (typeSlot t) (typeSlot k)) + 20 ≤ M)
    (e : (minimum (A.conj (exceptions A L F)) L).ren ρ ∈ Δ) :
    RPrv M P 20 Δ ((minimum (sub A F) (binary L (wk k))).ren (put ρ z)) := by
  let U := A.conj (exceptions A L F)
  refine RPrv.impI (a:=(Form.ex t (sub A F)).ren (put ρ z))
    (b:=(hasLeast A L F).ren (put ρ z)) ?_
  refine RPrv.contra ?_ (by rw [sz_ren]; have := leastSize A L F; omega)
  refine RPrv.impE (a:=(Form.ex t U).ren ρ) (b:=(Form.ex t (first U L)).ren ρ)
    (.tail _ (.tail _ e)) ?_ ?_
  · refine openEx (sub A F) (put ρ z) (.tail _ (.head _)) ?_
    unfold Form.up
    rw [ren_ren]
    refine giveEx U (above t ρ) .z ?_
    refine (enterCounter A L F _ (.s z) .z ?_ ?_).mono (by decide)
    · rw [← liftHead (sub A F)]
      exact .head _
    · rw [← under₁]
      exact .tail _ (.head _)
  · refine openEx (first U L) ρ (.head _) ?_
    exact noFirst A L F _ .z (by have := exceptionsSize A L F; rw [sz]; omega) (.head _)

private theorem guarded (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g))
    (w : max (max (max (sz A) (sz L)) (sz F)) (max (typeSlot t) (typeSlot k)) + 20 ≤ M)
    (e : minimum (A.conj (exceptions A L F)) L ∈ Γ) :
    RPrv M P 80 Γ (.all k (minimum (sub A F) (binary L (wk k)))) := by
  rw [← renId (Form.all k (minimum (sub A F) (binary L (wk k))))]
  refine giveAll (minimum (sub A F) (binary L (wk k))) idR ?_
  rw [← renId (minimum (A.conj (exceptions A L F)) L)] at e
  exact (atParameter A L F (above k idR) .z w (up₀ k e)).mono (by decide)

/-- A single minimum suffices for every value of the parameter. -/
theorem fromPredicate (A : Form (t::g)) (L : Form (t::t::g)) (F : Form (t::k::g))
    (w : max (max (max (sz A) (sz L)) (sz F)) (max (typeSlot t) (typeSlot k)) + 50 ≤ M)
    (e : minimum (A.conj (exceptions A L F)) L ∈ Γ) :
    RPrv M P 80 Γ (.all k (minimum ((A.ren (keepArg t k)).conj F) (binary L (wk k)))) :=
  guarded A L F (by omega) e

def counterBody (A : Form (t::g)) (L : Form (t::t::g)) :=
  exceptions A L (.mem (.s .z) .z)

def counter (A : Form (t::g)) (L : Form (t::t::g)) :=
  A.conj (counterBody A L)

theorem counterSize (A : Form (t::g)) (L : Form (t::t::g)) :
    sz (counter A L) ≤ max (max (sz A) (sz L)) (typeSlot t) + 13 := by
  have a := leastSize A L (Form.mem (.s .z) .z)
  simp only [counter,counterBody,exceptions,witness,sz,sz_ren,typeSlot] at a ⊢
  omega

theorem allMinSize (A : Form (t::g)) (L : Form (t::t::g)) :
    sz (allMin A L) ≤ max (max (sz A) (sz L)) (typeSlot t) + 15 := by
  have a := minBound (members A) (binary L (wk (pwr t)))
  simp only [members,binary,sz_ren,allMin,sz,sz_all,typeSlot] at a ⊢
  omega

/-- One definable minimum rules out every nonempty subclass without a least member. -/
theorem fromCounter (A : Form (t::g)) (L : Form (t::t::g))
    (w : max (max (sz A) (sz L)) (typeSlot t) + 50 ≤ M)
    (e : minimum (counter A L) L ∈ Γ) : RPrv M P 80 Γ (allMin A L) := by
  refine guarded A L (.mem (.s .z) .z) ?_ e
  simp only [sz,typeSlot]
  omega

#print axioms fromPredicate
#print axioms fromCounter
end FiniteTypes.Ordered.High
