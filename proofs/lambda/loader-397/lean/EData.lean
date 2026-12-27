-- maxilism | CC BY 4.0 for original contributions
import BProgress

/- A local action may test any proposed output, at a cut or on the
   whole book. This extra output coordinate is needed to encode priority:
   a later clause fires only if an earlier one cannot emit anything. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h l : Ctx} {t i : Lev}

structure View (t : Lev) (g : Ctx) where
  base : V g (book (cell t))
  stop : Option (V g (cell t))

def before (B : V g (book (cell t))) (z : V g (cell t)) : View t g := ⟨B,some z⟩
def whole (B : V g (book (cell t))) : View t g := ⟨B,none⟩

def View.ren (S : View t g) (ρ : Ren g h) : View t h := ⟨ρ S.base,S.stop.map ρ⟩

def View.has (S : View t g) (x : V g (cell t)) := match S.stop with
  | none => pt S.base x
  | some z => lt S.base x z

def works (S T : View t g) :=
  (Form.all (cell t) (((S.ren (wk (cell t))).has .z).iffF ((T.ren (wk (cell t))).has .z))).conj
    (.all (cell t) (((S.ren (wk (cell t))).has .z).imp (agree (.s S.base) (.s T.base) .z)))

theorem View.renRen (S : View t g) (ρ : Ren g h) (σ : Ren h l) :
    (S.ren ρ).ren σ = S.ren (thenR ρ σ) := by
  rcases S with ⟨B,_|x⟩ <;> rfl

theorem View.renId (S : View t g) (ρ : Ren g g) (e : ∀ {j} (x : V g j), ρ x = x) : S.ren ρ = S := by
  rcases S with ⟨B,_|x⟩ <;> simp only [View.ren,Option.map,e]

theorem View.baseRen (S : View t g) (ρ : Ren g h) : (S.ren ρ).base = ρ S.base := rfl

theorem View.hasRen (S : View t g) (x : V g (cell t)) (ρ : Ren g h) :
    (S.has x).ren ρ = (S.ren ρ).has (ρ x) := by
  rcases S with ⟨B,_|z⟩
  · exact ptRen _ _ _
  · exact ltRen _ _ _ _

theorem View.hasSize (S : View t g) (x : V g (cell t)) : sz (S.has x) ≤ typeSlot t+152 := by
  rcases S with ⟨B,_|z⟩
  · exact ptSize _ _
  · exact ltSize _ _ _

theorem worksRen (S T : View t g) (ρ : Ren g h) : (works S T).ren ρ = works (S.ren ρ) (T.ren ρ) := by
  simp only [works,Form.ren,allRen,Form.iffF,impRen,View.hasRen,View.renRen,agreeRen]; rfl

theorem worksAt (S T : View t g) (x : V g (cell t)) {M P : Nat} {Γ : Hyps g} (i : works S T ∈ Γ) :
    RPrv M P 5 Γ ((S.has x).iffF (T.has x)) := by
  refine .andE i (.allE (.head _) x ?_)
  simp only [Form.atV,Form.iffF,impRen,Form.ren,View.hasRen,View.renRen]
  rw [S.renId (thenR (wk (cell t)) (plug x)) (fun _ => rfl),T.renId (thenR (wk (cell t)) (plug x)) (fun _ => rfl)]
  exact .hyp (.head _)

structure Act (t : Lev) where
  run : ∀ {g : Ctx}, View t g → V g (cell t) → Form g
  ren : ∀ {g h : Ctx} (S : View t g) (x : V g (cell t)) (ρ : Ren g h),
    (run S x).ren ρ = run (S.ren ρ) (ρ x)
  size : Nat
  bound : ∀ {g : Ctx} (S : View t g) (x : V g (cell t)), sz (run S x) ≤ size

def fires (A : Act t) (S : View t g) := Form.ex (cell t) (A.run (S.ren (wk (cell t))) .z)

theorem firesRen (A : Act t) (S : View t g) (ρ : Ren g h) : (fires A S).ren ρ = fires A (S.ren ρ) := by
  simp only [fires,Form.ren,A.ren,View.renRen]; rfl

theorem firesSize (A : Act t) (S : View t g) : sz (fires A S) ≤ max (typeSlot t+2) A.size+1 := by
  have := A.bound (S.ren (wk (cell t))) .z
  simp only [fires,sz,cell,typeSlot] at *; omega

theorem firesAt (A : Act t) (S : View t g) (x : V g (cell t)) :
    (A.run (S.ren (wk (cell t))) .z).atV x = A.run S x := by
  rw [Form.atV,A.ren,View.renRen,S.renId (thenR (wk (cell t)) (plug x)) (fun _ => rfl)]; rfl

def Act.prior (A : Act t) : Rule (cell t) := A.run (before (.s .z) .z) .z
def Act.next (A : Act t) : Rule (cell t) := A.run (whole (.s .z)) .z

theorem Act.priorAt (A : Act t) (B : V g (book (cell t))) (z : V g (cell t)) :
    tick A.prior B z = A.run (before B z) z := by rw [tick,Act.prior,A.ren]; rfl

theorem Act.nextAt (A : Act t) (B : V g (book (cell t))) (z : V g (cell t)) :
    tick A.next B z = A.run (whole B) z := by rw [tick,Act.next,A.ren]; rfl

structure Local (A : Act t) (K M P d : Nat) : Prop where
  unique : ∀ {g : Ctx} {Γ : Hyps g} {S : View t g} {x y : V g (cell t)},
    lin S.base ∈ Γ → A.run S x ∈ Γ → A.run S y ∈ Γ → RPrv M P d Γ (Eqv x y)
  stable : ∀ {g : Ctx} {Γ : Hyps g} {S T : View t g} (x : V g (cell t)),
    lin S.base ∈ Γ → lin T.base ∈ Γ → works S T ∈ Γ → RPrv M P d Γ ((A.run S x).iffF (A.run T x))
  new : ∀ {g : Ctx} {Γ : Hyps g} {S : View t g} {x : V g (cell t)},
    lin S.base ∈ Γ → A.run S x ∈ Γ → RPrv M P d Γ (S.has x).neg
  safe : Safe A.prior K M P d

/-- Left-biased choice. -/
def pick (A D : Act t) : Act t where
  run S x := (A.run S x).or ((fires A S).neg.conj (D.run S x))
  ren S x ρ := by simp only [Form.or,Form.ren,A.ren,D.ren,firesRen]
  size := max (typeSlot t+2) (max A.size D.size)+6
  bound S x := by
    have := A.bound S x; have := D.bound S x; have := firesSize A S
    rw [sz_or,sz,sz]; omega

theorem pickRun (A D : Act t) (S : View t g) (x : V g (cell t)) :
    (pick A D).run S x = (A.run S x).or ((fires A S).neg.conj (D.run S x)) := rfl

#print axioms worksAt
end FiniteTypes.Birth
