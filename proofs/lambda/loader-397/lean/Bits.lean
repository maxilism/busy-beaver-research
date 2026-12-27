-- maxilism | CC BY 4.0 for original contributions
import Text

/-! Binary lambda calculus and full beta reduction. -/
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Audit
open BBZ.Head BBZ.Head.E BBZ.Beta

/-- Published encoding (OEIS A333479, Tromp): 00 M for λM, 01 M N for M N, 1^i 0 for the variable bound by the i-th λ, i ≥ 1. -/
def encode : E → List Bool
  | .lam t => false :: false :: encode t
  | .ap t u => false :: true :: (encode t ++ encode u)
  | .var j => List.replicate (j+1) true ++ [false]
/-- Reads one term from the front of a bit list. Returns it and the rest. -/
def decode : Nat → List Bool → Option (E × List Bool)
  | 0, _ => none
  | f+1, false :: false :: l => (decode f l).map fun r => (.lam r.1,r.2)
  | f+1, false :: true :: l => match decode f l with
    | some (t,l) => (decode f l).map fun r => (.ap t r.1,r.2)
    | none => none
  | _+1, true :: false :: l => some (.var 0,l)
  | f+1, true :: true :: l => match decode f (true :: l) with
    | some (.var j,l) => some (.var (j+1),l)
    | _ => none
  | _+1, _ => none
theorem encode_length (t : E) : (encode t).length = size t := by
  induction t with
  | var j => simp [encode,size]
  | lam t ih => simp only [encode,size,List.length_cons,ih]
  | ap t u ih jh => simp only [encode,size,List.length_cons,List.length_append,ih,jh]
theorem size_pos (t : E) : 2 ≤ size t := by cases t <;> simp only [size] <;> omega
/-- Decoding gives back the term, whatever follows it: the code is uniquely readable. -/
theorem decode_encode (t : E) : ∀ (f : Nat) (l : List Bool), size t ≤ f → decode f (encode t ++ l) = some (t,l) := by
  induction t with
  | var j =>
    induction j with
    | zero => intro f l h; obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by simp only [size] at h; omega⟩; rfl
    | succ j ih =>
      intro f l h; obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by simp only [size] at h; omega⟩
      have := ih f l (by simp only [size] at h ⊢; omega)
      simp only [encode,List.replicate_succ,List.cons_append] at this ⊢
      rw [decode,this]
  | lam t ih =>
    intro f l h; simp only [size] at h; obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    simp only [encode,List.cons_append,decode,ih f l (by omega)]; rfl
  | ap t u ih jh =>
    intro f l h; simp only [size] at h; obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    have a := size_pos t; have b := size_pos u
    simp only [encode,List.cons_append,List.append_assoc,decode,ih f _ (show size t ≤ f by omega),jh f l (by omega)]; rfl
theorem encode_inj {t u : E} (h : encode t = encode u) : t = u := by
  have a := decode_encode t (size t + size u) [] (by omega)
  have b := decode_encode u (size t + size u) [] (by omega)
  rw [h,b] at a; exact (Prod.mk.inj (Option.some.inj a)).1.symm

def bits (l : List Nat) : List Bool := l.map (· == 1)

/-- Any number of steps, possibly none. -/
inductive Many : E → E → Prop where
  | refl (t) : Many t t
  | step {t u v} : Step t u → Many u v → Many t v
theorem many_iff (t u : E) : Many t u ↔ Reds t u := by
  constructor
  · intro h; induction h with | refl t => exact .refl t | step a _ ih => exact .step ((step_iff _ _).mp a) ih
  · intro h; induction h with | refl t => exact .refl t | step a _ ih => exact .step ((step_iff _ _).mpr a) ih
end Audit
#print axioms Audit.encode_inj
#print axioms Audit.many_iff
