-- maxilism | CC BY 4.0 for original contributions
import NBeta
/-! Audit: the definitions in NBeta against the textbook ones (Pierce, Types and Programming Languages, chapter 6):
    shift, substitution for one index, and the beta rule `(λ.t) v → shift (-1) (subst 0 (shift 1 v) t)`. -/
set_option autoImplicit false
namespace Audit
open BBZ.Head BBZ.Head.E BBZ.Beta

/-- shift by +1 the indices ≥ c -/
def up (c : Nat) : E → E
  | .var k => if k < c then .var k else .var (k+1)
  | .lam t => .lam (up (c+1) t)
  | .ap t u => .ap (up c t) (up c u)
/-- shift by -1 the indices ≥ c -/
def down (c : Nat) : E → E
  | .var k => if k < c then .var k else .var (k-1)
  | .lam t => .lam (down (c+1) t)
  | .ap t u => .ap (down c t) (down c u)
/-- [j ↦ s] t -/
def subst (j : Nat) (s : E) : E → E
  | .var k => if k = j then s else .var k
  | .lam t => .lam (subst (j+1) (up 0 s) t)
  | .ap t u => .ap (subst j s t) (subst j s u)
def contract (t v : E) : E := down 0 (subst 0 (up 0 v) t)

inductive Step : E → E → Prop where
  | beta (t v) : Step (.ap (.lam t) v) (contract t v)
  | left {t t'} (u) : Step t t' → Step (.ap t u) (.ap t' u)
  | right (t) {u u'} : Step u u' → Step (.ap t u) (.ap t u')
  | lam {t t'} : Step t t' → Step (.lam t) (.lam t')

/-! the renaming and substitution of NBeta, as functions of the binder depth -/
def rk (c : Nat) (k : Nat) : Nat := if k < c then k else k+1
theorem upr_rk (c : Nat) : ∀ j, upr (rk c) j = rk (c+1) j := by
  intro j; cases j with
  | zero => simp [upr,rk]
  | succ j => simp only [upr,rk]; repeat' split
              all_goals omega
theorem up_ren (t : E) : ∀ c, up c t = ren (rk c) t := by
  induction t with
  | var k => intro c; simp only [up,ren,rk]; split <;> rfl
  | lam t ih => intro c; simp only [up,ren,ih]; rw [ren_ext t (upr_rk c)]
  | ap t u ih jh => intro c; simp only [up,ren,ih,jh]
theorem up_succ (t : E) : up 0 t = ren Nat.succ t := by
  rw [up_ren]; exact ren_ext t fun j => by simp [rk]

/-- shifted n times -/
def ups' : Nat → E → E
  | 0, v => v
  | n+1, v => up 0 (ups' n v)
def sg (c : Nat) (v : E) (k : Nat) : E := if k < c then .var k else if k = c then ups' c v else .var (k-1)
theorem ups_sg (c : Nat) (v : E) : ∀ j, ups (sg c v) j = sg (c+1) v j := by
  intro j; cases j with
  | zero => simp [ups,sg]
  | succ j =>
    simp only [ups,sg]
    by_cases a : j < c
    · rw [ite_eq_left a,ite_eq_left (by omega)]; rfl
    · by_cases b : j = c
      · subst b; rw [ite_eq_right a,ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left rfl,ups',up_succ]
      · rw [ite_eq_right a,ite_eq_right b,ite_eq_right (by omega),ite_eq_right (by omega)]; simp only [ren]; congr 1; omega
/-- down after up is the identity, at every depth -/
theorem down_up (t : E) : ∀ c, down c (up c t) = t := by
  induction t with
  | var k => intro c; simp only [up]; split
             · simp only [down]; rw [ite_eq_left ‹_›]
             · simp only [down]; rw [ite_eq_right (by omega)]; rfl
  | lam t ih => intro c; simp only [up,down,ih]
  | ap t u ih jh => intro c; simp only [up,down,ih,jh]
theorem up_up (t : E) : ∀ a c, a ≤ c → up (c+1) (up a t) = up a (up c t) := by
  induction t with
  | var k =>
    intro a c h
    by_cases h1 : k < a
    · simp [up,h1,show k < c by omega,show k < c+1 by omega]
    · by_cases h2 : k < c
      · simp [up,h1,h2]
      · simp [up,h1,h2,show ¬ k+1 < a by omega]
  | lam t ih => intro a c h; simp only [up,ih (a+1) (c+1) (by omega)]
  | ap t u ih jh => intro a c h; simp only [up,ih a c h,jh a c h]
theorem ups'_up (v : E) : ∀ c, ups' c (up 0 v) = up c (ups' c v) := by
  intro c; induction c with
  | zero => rfl
  | succ c ih => simp only [ups',ih]; rw [up_up _ 0 c (Nat.zero_le _)]
theorem contract_at (t : E) : ∀ c v, down c (subst c (ups' c (up 0 v)) t) = sub (sg c v) t := by
  induction t with
  | var k =>
    intro c v; simp only [subst,sub,sg]
    by_cases b : k = c
    · subst b; rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left rfl,ups'_up,down_up]
    · rw [ite_eq_right b]; simp only [down]; split
      · rfl
      · rfl
  | lam t ih =>
    intro c v; simp only [subst,down,sub]
    have := ih (c+1) v; simp only [ups'] at this
    rw [this,sub_ext t (ups_sg c v)]
  | ap t u ih jh => intro c v; simp only [subst,down,sub,ih,jh]
/-- The substitution of NBeta is the textbook one. -/
theorem contract_eq (t v : E) : contract t v = inst t v := by
  have := contract_at t 0 v
  simp only [ups'] at this
  rw [contract,this,inst]
  exact sub_ext t fun j => by cases j <;> simp [sg,cons,ups']
/-- One beta step is the textbook relation. -/
theorem step_iff (t u : E) : Step t u ↔ Beta t u := by
  constructor
  · intro h; induction h with
    | beta t v => rw [contract_eq]; exact .beta t v
    | left u _ ih => exact .left u ih
    | right t _ ih => exact .right t ih
    | lam _ ih => exact .under ih
  · intro h; induction h with
    | beta t v => rw [← contract_eq]; exact .beta t v
    | left u _ ih => exact .left u ih
    | right t _ ih => exact .right t ih
    | under _ ih => exact .lam ih

/-! normal form: no subterm of the form (λ.t) u -/
def redexFree : E → Bool
  | .var _ => true
  | .lam t => redexFree t
  | .ap (.lam _) _ => false
  | .ap t u => redexFree t && redexFree u
/-- leftmost outermost step -/
def next : E → Option E
  | .var _ => none
  | .lam t => (next t).map .lam
  | .ap (.lam t) u => some (inst t u)
  | .ap t u => match next t with
    | some t' => some (.ap t' u)
    | none => (next u).map (.ap t)
theorem next_some (t : E) : ∀ {u}, next t = some u → Beta t u := by
  induction t with
  | var k => intro u h; cases h
  | lam t ih => intro u h; simp only [next,Option.map_eq_some_iff] at h; obtain ⟨a,b,rfl⟩ := h; exact .under (ih b)
  | ap t v ih jh =>
    intro u h
    cases t with
    | lam t => simp only [next,Option.some.injEq] at h; subst h; exact .beta _ _
    | var k => simp only [next,Option.map_eq_some_iff] at h; obtain ⟨a,b,rfl⟩ := h; exact .right _ (jh b)
    | ap p q =>
      rw [next] at h; split at h
      · cases h; exact .left _ (ih ‹_›)
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨a,b,rfl⟩ := h; exact .right _ (jh b)
      · intro _ e; cases e
theorem next_none (t : E) : next t = none → redexFree t = true := by
  induction t with
  | var k => intro _; rfl
  | lam t ih => intro h; simp only [next,Option.map_eq_none_iff] at h; exact ih h
  | ap t v ih jh =>
    intro h
    cases t with
    | lam t => simp [next] at h
    | var k => simp only [next,Option.map_eq_none_iff] at h; simp only [redexFree,jh h,Bool.and_self]
    | ap p q =>
      rw [next] at h; split at h
      · cases h
      · simp only [Option.map_eq_none_iff] at h; rw [redexFree,ih ‹_›,jh h]; rfl; intro _ e; cases e
      · intro _ e; cases e
theorem redexFree_normal (t : E) : redexFree t = true → Normal t := by
  induction t with
  | var k => intro _ u h; cases h
  | lam t ih => intro h; exact normal_lam (ih h)
  | ap t v ih jh =>
    intro h u k
    cases k with
    | beta p q => cases h
    | left _ a => cases t with
      | lam t => cases h
      | var k => cases a
      | ap p q => rw [redexFree] at h; exact ih (Bool.and_eq_true_iff.mp h).1 _ a; intro _ e; cases e
    | right _ a => cases t with
      | lam t => cases h
      | var k => rw [redexFree] at h; exact jh (Bool.and_eq_true_iff.mp h).2 _ a; intro _ e; cases e
      | ap p q => rw [redexFree] at h; exact jh (Bool.and_eq_true_iff.mp h).2 _ a; intro _ e; cases e
/-- `Normal` means exactly: no redex anywhere. -/
theorem normal_iff (t : E) : Normal t ↔ redexFree t = true := by
  refine ⟨fun h => next_none t ?_,redexFree_normal t⟩
  cases e : next t with
  | none => rfl
  | some u => exact absurd (next_some t e) (h u)
end Audit
#print axioms Audit.step_iff
#print axioms Audit.normal_iff
