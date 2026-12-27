-- maxilism | CC BY 4.0 for original contributions
import SSafe

/- The supplied ambient set is enough to fire the parameterized action.
   It is not collected by the action, nor required by the local laws. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h : Ctx} {i t : Lev} {M P K H : Nat} {Γ : Hyps h}
variable {R : Rule (cell t)} {B : V h (book (cell t))} {z : V h (cell t)}
variable {x : V h (pwr i)} {a : Form (i::g)} {ρ : Ren g h}

private theorem missing (u : Le (pwr i) t) (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ)
    (n : (Guard.ok (guards R) x).neg ∈ Γ) (q : tag u z x ∈ Γ) : RPrv M P 20 Γ (pt B z).neg := by
  rw [guardedField R u] at n
  have := memberSize R z; have := ptSize B z
  have := Nat.le_max_left (typeSlot (cell t)) (sz R)
  unfold scale cost at *
  refine RPrv.have' _ (by rw [sz_iff]; omega) ((joinPt j z).mono (by decide)) (.negI (.negE (.tail _ (.tail _ n)) ?_))
  refine .exI z ?_
  simp only [Form.atV,Form.ren,tagRen,memberRen]
  exact .andI (.hyp (.tail _ (.tail _ q))) (.iff1 (.tail _ (.head _)) (.hyp (.head _)))

private theorem realize (u : Le (pwr i) t) (w : scale R+1000 ≤ M) (j : joined R B ∈ Γ)
    (n : (Guard.ok (guards R) x).neg ∈ Γ) (e : defines (whole B) a ρ x ∈ Γ) :
    RPrv M P (100*typeSlot t+520) Γ (ready (leaf u a) (whole B) ρ) := by
  have s := tagSize u (.z : V (cell t::h) (cell t)) (.s x)
  have y := w; unfold scale at y
  refine RPrv.have' _ (by simp only [sz,cell,typeSlot] at s ⊢; omega)
    ((tagExists u x (by omega)).mono (by omega)) (.exE (.head _) (.exHere ?_))
  rw [leafRun]
  have b := more_mem (cell t) (.tail (Form.ex (cell t) (tag u .z (.s x))) j)
  have l := more_mem (cell t) (.tail (Form.ex (cell t) (tag u .z (.s x))) n)
  have f := more_mem (cell t) (.tail (Form.ex (cell t) (tag u .z (.s x))) e)
  rw [Form.up,joinedRen] at b
  rw [Form.up,Form.ren,Guard.okRen] at l
  rw [Form.up,definesRen] at f
  refine .andI ((missing u w (.tail _ b) (.tail _ l) (.head _)).mono (by omega)) (.exI (.s x) ?_)
  simp only [Form.atV,Form.ren,tagRen,definesRen,View.renRen]
  exact .andI (.hyp (.head _)) (.hyp (.tail _ f))

theorem leafReady (u : Le (pwr i) t) (a : Form (i::g)) (ρ : Ren g h)
    (w : scale R+2*sz a+1000 ≤ M) (j : joined R B ∈ Γ) (n : (Guard.ok (guards R) x).neg ∈ Γ)
    (e : IsSet x (Guard.supported (guards R) (a.ren (lift i ρ))) ∈ Γ) :
    RPrv M P (100*typeSlot t+20*sz a+600) Γ (ready (leaf u a) (whole B) ρ) := by
  have w' : scale R+1000 ≤ M := by omega
  have p : Chart.Aligned M (.here (whole B)) (.final R) Γ := .union w' j
  have c := p.sets (P:=P) x (a.ren (lift i ρ))
  rw [sz_ren,Chart.finalExact] at c
  have b := (Chart.final R).exactSize (a.ren (lift i ρ))
  rw [Chart.finalExact,Chart.cap,sz_ren] at b
  have s := definesSize u (whole B) a ρ x
  have y := High.raiseSlot u; simp only [typeSlot] at y
  have h : 7*typeSlot t+220 ≤ scale R := by unfold scale; omega
  refine RPrv.have' _ ?_ (c.mono (by omega)) ?_
  · rw [sz_iff,sz_IsSet x (Guard.supported _ _)]
    have l : sz (defines (whole B) a ρ x) ≤ scale R+2*sz a+10 := Nat.le_trans s (by omega)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨l,by omega⟩) 4) (by omega)
  · refine RPrv.have' _ (Nat.le_trans s (by omega)) (RPrv.iff2 (.head _) (.hyp (.tail _ e))) ?_
    exact (realize u w' (.tail _ (.tail _ j)) (.tail _ (.tail _ n)) (.head _)).mono (by omega)

theorem fromExact (a : Guard.Template K H) (u : Le (pwr a.el) t)
    {Δ : Hyps (book (cell t)::pwr a.el::a.ctx)} (w : scale R+2*sz a.body+1000 ≤ M)
    (s : ∀ b ∈ exactHyps R a, b.up (book (cell t)) ∈ Δ) (j : joined R .z ∈ Δ)
    (n : (Guard.ok (guards R) (.s .z)).neg ∈ Δ) :
    RPrv M P (100*typeSlot t+20*sz a.body+600) Δ
      (ready (leaf u a.body) (whole .z) (thenR (wk (pwr a.el)) (wk (book (cell t))))) := by
  apply leafReady u a.body _ w j n
  have e := s _ (.head _)
  change (IsSet .z ((Guard.supported (guards R) a.body).ren (lift a.el (wk (pwr a.el))))).up (book (cell t)) ∈ Δ at e
  rw [Form.up,IsSet_ren,Guard.supportedRen,Guard.supportedRen,ren_ren] at e
  have l : (a.body.ren (fun v => lift a.el (wk (book (cell t))) (lift a.el (wk (pwr a.el)) v))) =
      a.body.ren (lift a.el (thenR (wk (pwr a.el)) (wk (book (cell t))))) := by
    apply ren_ext; intro i v; cases v <;> rfl
  rw [l] at e; exact e

#print axioms fromExact
end FiniteTypes.Birth
