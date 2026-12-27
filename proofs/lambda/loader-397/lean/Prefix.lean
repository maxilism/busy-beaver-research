-- maxilism | CC BY 4.0 for original contributions
import Refine

/- A numerical induction with the letter bound in its invariant.
   Context order in the step is letter, successor, predecessor, parameters. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g h : Ctx} {t i s : Lev} {M P d : Nat} {Γ : Hyps g}

def start (t : Lev) (Γ : Hyps g) := more t (zeroF .z :: more n Γ)
def stage (t : Lev) (Γ : Hyps g) :=
  more t (succF (.s .z) .z :: more n (more n Γ))

theorem inductParam (a : Form (t::n::g)) (x : VN g) (lo : high g ≤ 3)
    (l : sz (Form.all t a) + 1 ≤ M)
    (base : RPrv M P d (start t Γ) a)
    (step : RPrv M P d (a.ren (lift t (wk n)) :: stage t Γ)
      (a.ren (lift t (keepArg n n)))) :
    RPrv M P (d+5) Γ (.all t (a.ren (lift t (plug x)))) := by
  refine RPrv.induct (.all t a) x (.here _ lo) l ?_ ?_
  · exact .allI (base.mono (by omega))
  · apply RPrv.allI
    let b := a.ren (lift t (wk n))
    refine RPrv.allE (a:=b.ren (keepArg t t)) (.tail _ (.head _)) .z ?_
    rw [again]
    apply step.thin
    intro c j
    rcases List.mem_cons.mp j with rfl|j
    · exact .head _
    rcases List.mem_cons.mp j with rfl|j
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ j))

theorem firstRen (B : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) :
    (first B L).ren (lift t ρ) =
      first (B.ren (lift t ρ)) (L.ren (lift t (lift t ρ))) := by
  have e : (B.ren (keepArg t t)).ren (lift t (lift t ρ)) =
      (B.ren (lift t ρ)).ren (keepArg t t) :=
    ren_two _ _ _ _ _ (by intro j v; cases v <;> rfl)
  unfold first
  simp only [Form.all, Form.imp, Form.ren,e]

theorem minRen (B : Form (t::g)) (L : Form (t::t::g)) (ρ : Ren g h) :
    (minimum B L).ren ρ = minimum (B.ren (lift t ρ)) (L.ren (lift t (lift t ρ))) := by
  simp only [minimum,Form.imp,Form.ren,firstRen]

def initial (B : Form (t::g)) (L : Form (t::t::g)) : Form g :=
  .all t (B.imp (.all t (beats B L)))

theorem initialMin (B : Form (t::g)) (L : Form (t::t::g))
    (e : initial B L ∈ Γ) : RPrv M P 8 Γ (minimum B L) := by
  apply RPrv.impI
  refine RPrv.exE (.head _) (RPrv.exHere (RPrv.andI (.hyp (.head _)) ?_))
  let a := B.imp (.all t (beats B L))
  refine RPrv.allE (a:=a.ren (keepArg t t)) (.tail _ (more_mem t (.tail _ e))) .z ?_
  rw [again]
  exact RPrv.mp (a:=B) (.head _) (.hyp (.tail _ (.head _)))

theorem firstBound (B : Form (t::g)) (L : Form (t::t::g)) :
    sz (first B L) ≤ max (typeSlot t) (max (sz B) (sz L)) + 7 := by
  simp only [first,sz,sz_all,sz_imp,sz_ren]; omega

theorem minBound (B : Form (t::g)) (L : Form (t::t::g)) :
    sz (minimum B L) ≤ max (typeSlot t) (max (sz B) (sz L)) + 11 := by
  have b := firstBound B L
  simp only [minimum,sz,sz_imp]; omega

def scale (B : Form (pwr i::g)) (L K : Form (pwr i::pwr i::g))
    (C : Form (s::pwr i::g)) (T : Form (s::s::g)) :=
  max (max (typeSlot (pwr i)) (typeSlot s))
    (max (max (sz B) (sz L)) (max (sz K) (max (sz C) (sz T))))

theorem stepCost (B : Form (pwr i::g)) (L K : Form (pwr i::pwr i::g))
    (C : Form (s::pwr i::g)) (T : Form (s::s::g)) (l : scale B L K C T + 25 ≤ M) :
    sz (transitive L) ≤ M ∧ sz (advances L (byLetter C T) K) ≤ M ∧
    sz (covered (first B L) C) ≤ M ∧ sz (minimum (cutAt (first B L) C) T) ≤ M ∧
    sz (minimum (first B L) (byLetter C T)) ≤ M ∧
    max (typeSlot i) (max (sz (first B L)) (sz C)) + 2 ≤ M := by
  let m := scale B L K C T
  have h : typeSlot (pwr i) ≤ m ∧ typeSlot s ≤ m ∧ sz B ≤ m ∧ sz L ≤ m ∧ sz K ≤ m ∧
      sz C ≤ m ∧ sz T ≤ m := by unfold m scale; omega
  change m + 25 ≤ M at l
  have f : sz (first B L) ≤ m + 7 := by have := firstBound B L; omega
  have a : sz (cutAt (first B L) C) ≤ m + 9 := by
    simp only [cutAt,line,sz,sz_ren]; omega
  have b : sz (byLetter C T) ≤ m + 8 := by
    simp only [byLetter,sz,sz_all,sz_imp,sz_ren]; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [transitive,across,sz_up,sz_ren,sz_all,sz_imp]; omega
  · simp only [advances,follows,sz_ren,sz_all,sz_imp]; omega
  · simp only [covered,sz,sz_all,sz_imp]; omega
  · have := minBound (cutAt (first B L) C) T; omega
  · have := minBound (first B L) (byLetter C T); omega
  · simp only [typeSlot] at h; omega

/-- The data required at one step. None of these premises asks for
    a least word. The order T acts only on the projected coordinates. -/
structure Step (M P d : Nat) (Γ : Hyps g) (B : Form (pwr i::g))
    (L K : Form (pwr i::pwr i::g)) (C : Form (s::pwr i::g)) (T : Form (s::s::g)) : Prop where
  width : scale B L K C T + 25 ≤ M
  trans : RPrv M P d Γ (transitive L)
  next : RPrv M P d Γ (advances L (byLetter C T) K)
  defined : RPrv M P d Γ (covered (first B L) C)
  letters : RPrv M P d Γ (minimum (cutAt (first B L) C) T)

theorem Step.run {B : Form (pwr i::g)} {L K : Form (pwr i::pwr i::g)}
    {C : Form (s::pwr i::g)} {T : Form (s::s::g)}
    (u : Step M P d Γ B L K C T) :
    RPrv M P (max d 42 + 5) (minimum B L::Γ) (minimum B K) := by
  obtain ⟨a,b,c,e,f,l⟩ := stepCost B L K C T u.width
  let F := first B L
  let D := byLetter C T
  refine RPrv.have' _ a ((u.trans.thin fun _ j => .tail _ j).mono (by omega)) ?_
  refine RPrv.have' _ b ((u.next.thin fun _ j => .tail _ (.tail _ j)).mono (by omega)) ?_
  refine RPrv.have' _ c
    ((u.defined.thin fun _ j => .tail _ (.tail _ (.tail _ j))).mono (by omega)) ?_
  refine RPrv.have' _ e
    ((u.letters.thin fun _ j => .tail _ (.tail _ (.tail _ (.tail _ j)))).mono (by omega)) ?_
  refine RPrv.have' _ f
    ((project F C T (.tail _ (.head _)) (.head _) l).mono (by omega)) ?_
  exact (refineMinimum B L D K (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (by omega)).mono (by omega)

def shift (B : Form (pwr i::t::g)) (ρ : Ren g h) :=
  B.ren (lift (pwr i) (lift t ρ))

def orders (L : Form (pwr i::pwr i::t::n::g)) (ρ : Ren (n::g) h) :=
  L.ren (lift (pwr i) (lift (pwr i) (lift t ρ)))

theorem shifted (B : Form (pwr i::t::g)) (L : Form (pwr i::pwr i::t::n::g))
    (ρ : Ren (n::g) h) (σ : Ren g h) (e : ∀ {k} (v : V g k), ρ (.s v) = σ v) :
    (minimum (shift B (wk n)) L).ren (lift t ρ) = minimum (shift B σ) (orders L ρ) := by
  rw [minRen]
  unfold shift orders
  rw [ren_ren]
  congr 1
  apply ren_ext
  intro j v
  cases v with
  | z => rfl
  | s v =>
    cases v with
    | z => rfl
    | s v => exact congrArg V.s (congrArg V.s (e v))

def budget (B : Form (pwr i::t::g)) (L : Form (pwr i::pwr i::t::n::g)) :=
  max (max (typeSlot (pwr i)) (typeSlot t)) (max (sz B) (sz L))

theorem prefixMinimum (B : Form (pwr i::t::g)) (L : Form (pwr i::pwr i::t::n::g))
    (C : Form (s::pwr i::t::n::n::g)) (T : Form (s::s::t::n::n::g))
    (x : VN g) (lo : high g ≤ 3) (l : budget B L + 15 ≤ M)
    (base : RPrv M P d (start t Γ) (initial (shift B (wk n)) L))
    (step : Step M P d (stage t Γ) (shift B (thenR (wk n) (wk n)))
        (orders L (wk n)) (orders L (keepArg n n)) C T) :
    RPrv M P (max d 42 + 10) Γ (.all t (minimum B (orders L (plug x)))) := by
  let B₀ := shift B (wk n)
  let a := minimum B₀ L
  have q : sz (Form.all t a) + 1 ≤ M := by
    have b := minBound B₀ L
    unfold budget at l
    simp only [a,B₀,shift,sz_all,sz_ren] at *
    omega
  have eq : a.ren (lift t (plug x)) = minimum B (orders L (plug x)) := by
    rw [show a = minimum (shift B (wk n)) L from rfl,shifted B L (plug x) idR (by intros; rfl)]
    have e : shift B idR = B := by
      apply Form.ident
      intro j v
      cases v with
      | z => rfl
      | s v => cases v <;> rfl
    rw [e]
  rw [← eq]
  refine inductParam a x lo q ?_ ?_
  · have w : sz (initial B₀ L) ≤ M := by
      unfold budget at l
      simp only [initial,B₀,shift,beats,sz_imp,sz_all,sz_ren]
      omega
    refine RPrv.have' _ w (base.mono (by omega)) ?_
    exact (initialMin _ _ (.head _)).mono (by omega)
  · unfold a B₀
    rw [shifted B L (wk n) (thenR (wk n) (wk n)) (by intros; rfl),
        shifted B L (keepArg n n) (thenR (wk n) (wk n)) (by intros; rfl)]
    exact step.run

#print axioms prefixMinimum
end FiniteTypes.Ordered
