-- maxilism | CC BY 4.0 for original contributions
import GData

/-! Transport of extensionality in the guarded interpretation. Agreement
    on the carrier is ambient agreement because each side is supported on
    the carrier. The proof is built in a four-formula context, then thinned
    into the arbitrary translated hypotheses. Calculus: hzyhhzy, Free Return. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free Ordered.High
variable {A : Domain} {K M P d : Nat} {g : Ctx} {i k : Lev} {Γ Δ : Hyps g}

/-- Eliminate a guarded universal at the fresh variable, if its guard
    follows in the current hypotheses. -/
private theorem guardedHere {B : Form (pwr i::g)} {Θ : Hyps (pwr i::g)}
    (h : sz B + 1 ≤ M)
    (m : ((Form.ex (pwr i) ((ok A .z).conj B.neg)).neg).up (pwr i) ∈ Θ)
    (p : RPrv M P d Θ (ok A .z)) : RPrv M P (d+2) Θ B := by
  refine .contra (.negE (.tail _ m) (.exHere (.andI ?_ (.hyp (.head _))))) h
  exact p.thin fun _ j => .tail _ j

/-- Downward support in a context containing the two relevant hypotheses. -/
private theorem lowerMember (f : Frame A K M P d) (x : V g (pwr (pwr i))) (y : V g (pwr i))
    (w : typeSlot (pwr (pwr i)) < K) (j : Form.mem x y ∈ Γ) (c : ok A x ∈ Γ) :
    RPrv M P d Γ (ok A y) := by
  refine (f.down x y w).thin ?_
  intro a h
  rcases List.mem_cons.mp h with rfl | h
  · exact j
  · rw [List.mem_singleton] at h; exact h.symm ▸ c

/-- From agreement on guarded test points to agreement on every point.
    Each implication uses support of its own antecedent, never an assumption
    that an arbitrary fresh test point already lies in the carrier. -/
theorem ambientSame (f : Frame A K M P d) (x y : V g (pwr k)) (w : typeSlot (pwr k) < K)
    (m : rel A (same x y) ∈ Γ) (cx : ok A x ∈ Γ) (cy : ok A y ∈ Γ) :
    RPrv M P (d+8) Γ (same x y) := by
  cases k with
  | n => exact .hyp m
  | pwr i =>
    let B : Form (pwr i::g) := (Form.mem (.s x) .z).iffF (.mem (.s y) .z)
    have h : sz B + 1 ≤ M := by
      have := f.size i
      simp only [B,sz_iff,sz,typeSlot] at *; omega
    have mx := more_mem (pwr i) cx
    have my := more_mem (pwr i) cy
    rw [Form.up,okRen] at mx my
    refine .allI (.iffI ?_ ?_)
    · refine .have' B (by omega) (guardedHere h (.tail _ (more_mem _ m)) ?_)
        (.iff1 (.head _) (.hyp (.tail _ (.head _))))
      exact lowerMember f (.s x) .z w (.head _) (.tail _ mx)
    · refine .have' B (by omega) (guardedHere h (.tail _ (more_mem _ m)) ?_)
        (.iff2 (.head _) (.hyp (.tail _ (.head _))))
      exact lowerMember f (.s y) .z w (.head _) (.tail _ my)

/-- All size checks are discharged before thinning. No `Small M Δ`
    premise is imposed on the translated context. -/
theorem extSmall (f : Frame A K M P d) (c : Covers A Δ) (x y : V g (pwr k))
    (u : V g (pwr (pwr k))) (w : 4*high g < K) (m : rel A (same x y) ∈ Δ)
    (j : Form.mem u x ∈ Δ) (l : (Form.mem u y).neg ∈ Δ) : RTree (wid M) P (d+9) Δ := by
  have lv := high_var x
  have slot : typeSlot (pwr k) < K := by omega
  have room := f.size k
  have sxy : sz (same x y) ≤ M := by rw [sz_same]; simp only [typeSlot] at slot; omega
  have srel : sz (rel A (same x y)) ≤ M := by
    have hs := sizeRel A (M:=M-(8*K+180)) (fun i => by have := f.size i; omega) (same x y)
    rw [sz_same] at hs
    simp only [typeSlot] at slot; omega
  let Θ : Hyps g := [.mem u x,rel A (same x y),ok A x,ok A y]
  have sm0 : Small M (g:=g) [] := ⟨by omega, by omega, fun _ h => nomatch h⟩
  have sm : Small M Θ :=
    (((sm0.cons (by rw [okSize]; omega)).cons (by rw [okSize]; omega)).cons srel).cons
      (by rw [sz]; omega)
  have proof : RPrv M P (d+9) Θ (.mem u y) := by
    refine .have' _ sxy (ambientSame f x y slot (by inn) (by inn) (by inn)) ?_
    exact .extI u (.head _) (.tail _ (.head _))
  refine (proof sm (by rw [sz]; omega)).thin (Nat.le_refl _) ?_
  intro a e
  simp only [Θ,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl | rfl | rfl | rfl | rfl
  · exact l
  · exact j
  · exact m
  · exact c x
  · exact c y

theorem ext (f : Frame A K M P d) (c : Covers A Δ) (x y : V g (pwr k)) (u : V g (pwr (pwr k)))
    (w : 4*high g < K) (m : rel A (same x y) ∈ Δ) (j : Form.mem u x ∈ Δ)
    (l : (Form.mem u y).neg ∈ Δ) : RTree (wid M) P (d+120) Δ :=
  (extSmall f c x y u w m j l).taller (by omega)

#print axioms ext
end FiniteTypes.Guard
