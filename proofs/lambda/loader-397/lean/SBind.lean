-- maxilism | CC BY 4.0 for original contributions
import SData

set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h l : Ctx} {t i : Lev}

/-- Existence of an output with the supplied parameters. -/
def ready (F : Prog t g) (S : View t h) (ρ : Ren g h) :=
  Form.ex (cell t) (F.run (S.ren (wk (cell t))) (thenR ρ (wk (cell t))) .z)

def eligible (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) :=
  (S.permit x).conj (ready F S (put ρ x))

def wins (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) :=
  Form.all i ((eligible F (S.ren (wk i)) (thenR ρ (wk i)) .z).imp ((S.ren (wk i)).cmp (.s x) .z))

def chosen (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) (z : V h (cell t)) :=
  (S.permit x).conj ((F.run S (put ρ x) z).conj (wins F S ρ x))

theorem afterPut (ρ : Ren g h) (x : V h i) (σ : Ren h l) :
    @thenR _ _ _ (@put _ _ _ ρ x) σ = @put _ _ _ (thenR ρ σ) (σ x) := by
  funext j v; cases v <;> rfl

theorem readyRen (F : Prog t g) (S : View t h) (ρ : Ren g h) (σ : Ren h l) :
    (ready F S ρ).ren σ = ready F (S.ren σ) (thenR ρ σ) := by
  simp only [ready,Form.ren,F.ren,View.renRen]; rfl

theorem eligibleRen (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) (σ : Ren h l) :
    (eligible F S ρ x).ren σ = eligible F (S.ren σ) (thenR ρ σ) (σ x) := by
  simp only [eligible,Form.ren,View.permitRen,readyRen,afterPut]

theorem winsRen (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) (σ : Ren h l) :
    (wins F S ρ x).ren σ = wins F (S.ren σ) (thenR ρ σ) (σ x) := by
  simp only [wins,allRen,impRen,eligibleRen,View.cmpRen,View.renRen]; rfl

theorem chosenRen (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i)
    (z : V h (cell t)) (σ : Ren h l) :
    (chosen F S ρ x z).ren σ = chosen F (S.ren σ) (thenR ρ σ) (σ x) (σ z) := by
  simp only [chosen,Form.ren,View.permitRen,F.ren,winsRen,afterPut]

theorem readySize (F : Prog t g) (S : View t h) (ρ : Ren g h) :
    sz (ready F S ρ) ≤ max (typeSlot t+2) F.size+1 := by
  have := F.bound (S.ren (wk (cell t))) (thenR ρ (wk (cell t))) .z
  simp only [ready,sz,cell,typeSlot] at *; omega

def amount (F : Prog t (i::g)) := max (7*typeSlot t+typeSlot i+200) F.size

theorem eligibleSize (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) :
    sz (eligible F S ρ x) ≤ amount F+2 := by
  have := S.permitSize x; have := readySize F S (put ρ x); rw [eligible,sz,amount]; omega

theorem winsSize (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) :
    sz (wins F S ρ x) ≤ amount F+10 := by
  have := (S.ren (wk i)).cmpSize (.s x) .z; have := eligibleSize F (S.ren (wk i)) (thenR ρ (wk i)) .z
  rw [wins,sz_all,sz_imp]; unfold amount at *; omega

theorem chosenSize (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) (z : V h (cell t)) :
    sz (chosen F S ρ x z) ≤ amount F+12 := by
  have := S.permitSize x; have := F.bound S (put ρ x) z; have := winsSize F S ρ x
  rw [chosen,sz,sz]; unfold amount at *; omega

def bind (F : Prog t (i::g)) : Prog t g where
  run S ρ z := .ex i (chosen F (S.ren (wk i)) (thenR ρ (wk i)) .z (.s z))
  ren S ρ z σ := by simp only [Form.ren,chosenRen,View.renRen]; rfl
  size := amount F+13
  bound S ρ z := by
    have := chosenSize F (S.ren (wk i)) (thenR ρ (wk i)) .z (.s z)
    rw [sz]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨ (by unfold amount; omega),this⟩) _

theorem bindAt (F : Prog t (i::g)) (S : View t h) (ρ : Ren g h) (x : V h i) (z : V h (cell t)) :
    (chosen F (S.ren (wk i)) (thenR ρ (wk i)) .z (.s z)).atV x = chosen F S ρ x z := by
  rw [Form.atV,chosenRen,View.renRen,S.renId (thenR (wk i) (plug x)) (fun _ => rfl)]; rfl

theorem readyAt (F : Prog t g) (S : View t h) (ρ : Ren g h) (x : V h (cell t)) :
    (F.run (S.ren (wk (cell t))) (thenR ρ (wk (cell t))) .z).atV x = F.run S ρ x := by
  rw [Form.atV,F.ren,View.renRen,S.renId (thenR (wk (cell t)) (plug x)) (fun _ => rfl)]; rfl

#print axioms bindAt
end FiniteTypes.Birth
