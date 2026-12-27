-- maxilism | CC BY 4.0 for original contributions
import UIndCore

/- Universal closure of all parameters but the induction variable. The
   two RTree rules only add two levels per quantified parameter. -/
set_option autoImplicit false
namespace FiniteTypes.UInd
open Lev BBZ.Free
variable {g h l : Ctx} {k : Lev} {K P d : Nat} {Γ : Hyps h}

private def exchange : Ren (n::k::g) (k::n::g)
  | _, .z => .s .z
  | _, .s .z => .z
  | _, .s (.s v) => .s (.s v)

private def wrap (a : Form (n::k::g)) : Form (n::g) := .all k (a.ren exchange)

def bind : {g : Ctx} → Form (n::g) → Form [n]
  | [], a => a
  | _::_, a => bind (wrap a)

def out (a : Form (n::g)) (x : VN h) : Form h :=
  (bind a).ren (put (fun {_} (v : V [] _) => nomatch v) x)

private theorem rWrap (a : Form (n::k::g)) : r (wrap a) = r a + 2 := by rw [wrap,rAll,rRen]

theorem rBind (a : Form (n::g)) : r (bind a) = r a + 2*g.length := by
  induction g with
  | nil => rfl
  | cons k g ih => rw [bind,ih,rWrap,List.length_cons]; omega

theorem rOut (a : Form (n::g)) (x : VN h) : r (out a x) = r a + 2*g.length := by
  rw [out,rRen,rBind]

theorem outRen (a : Form (n::g)) (x : VN h) (τ : Ren h l) : (out a x).ren τ = out a (τ x) := by
  refine Form.comp _ _ _ _ ?_
  intro i v; cases v with
  | z => rfl
  | s v => nomatch v

theorem outLow (a : Form (n::g)) : Low 3 (out a (.z : VN (n::h))) := by
  refine ⟨[], bind a, (fun {_} (v : V [] _) => nomatch v), by decide, ren_ext _ _ _ ?_⟩
  intro i v; cases v with
  | z => rfl
  | s v => nomatch v

/-- Specialization to an arbitrary tuple of parameters. -/
theorem bindE (a : Form (n::g)) (ρ : Ren g h) (x : VN h) (i : out a x ∈ Γ)
    (f : r a + 2*g.length < K) (z : high h < K)
    (q : RTree K P d (a.ren (put ρ x)::Γ)) : RTree K P (d+2*g.length) Γ := by
  induction g generalizing d with
  | nil =>
    have t : out a x = a.ren (put ρ x) := by
      refine ren_ext _ _ _ ?_
      intro j v; cases v with
      | z => rfl
      | s v => nomatch v
    rw [t] at i
    refine th q ?_
    intro c m; rcases List.mem_cons.mp m with rfl|m; exact i; exact m
  | cons k g ih =>
    simp only [List.length_cons] at f ⊢
    let σ : Ren g h := fun u => ρ (.s u)
    refine .taller (ih (d:=d+2) (wrap a) σ i (by rw [rWrap]; omega) ?_) (by omega)
    refine allUseAt (a.ren exchange) (put σ x) (ρ .z) (.head _) (by rw [rRen]; omega) z ?_
    have t : (a.ren exchange).ren (put (put σ x) (ρ .z)) = a.ren (put ρ x) := by
      refine Form.comp _ _ _ _ ?_
      intro j v; cases v with
      | z => rfl
      | s v => cases v <;> rfl
    rw [t]
    refine th q ?_
    intro c m; rcases List.mem_cons.mp m with rfl|m; exact .head _; exact .tail _ (.tail _ m)

/-- To refute failure of a universal closure, assume a tuple of fresh
    parameters witnessing failure. No weakening of a given tree across
    variable contexts is needed. -/
theorem bindI (a : Form (n::g)) (x : VN h) (i : (out a x).neg ∈ Γ)
    (f : r a + 2*g.length < K) (w : high g < K) (z : high h < K)
    (p : ∀ {l : Ctx} (ρ : Ren g l) (τ : Ren h l) (Θ : Hyps l), high l < K →
      (∀ c, c ∈ Γ → c.ren τ ∈ Θ) → (a.ren (put ρ (τ x))).neg ∈ Θ → RTree K P d Θ) :
    RTree K P (d+2*g.length) Γ := by
  induction g generalizing d with
  | nil =>
    exact p (fun {_} (u : V [] _) => nomatch u) (fun v => v) Γ z
      (fun _ m => by rwa [Form.ident _ _ (fun _ => rfl)]) i
  | cons k g ih =>
    simp only [List.length_cons,high] at f w ⊢
    refine .taller (ih (d:=d+2) (wrap a) i (by rw [rWrap]; omega) (by omega) ?_) (by omega)
    intro l ρ τ Θ t m j
    refine allFail (a:=(a.ren exchange).ren (lift k (put ρ (τ x)))) j
      (by rw [rRen,rRen]; omega) t ?_
    let σ : Ren (k::g) (k::l) := lift k ρ
    let ξ : Ren h (k::l) := fun v => .s (τ v)
    have eq : (a.ren exchange).ren (lift k (put ρ (τ x))) = a.ren (put σ (ξ x)) := by
      refine Form.comp _ _ _ _ ?_
      intro u v; cases v with
      | z => rfl
      | s v => cases v <;> rfl
    rw [eq]
    refine p σ ξ _ (by simp only [high]; omega) ?_ (.head _)
    intro c j
    have e := more_mem k (m c j)
    rw [Form.up,ren_ren] at e
    exact .tail _ e

#print axioms bindI
#print axioms bindE
end FiniteTypes.UInd
