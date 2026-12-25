-- maxilism | CC BY 4.0
import SimD
import Beats
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
namespace CSource
/-- b knows at least as much as a. -/
def Kn {α : Type} (a b : Option α) : Prop := ∀ n, a = some n → b = some n
theorem Kn.refl {α : Type} (a : Option α) : Kn a a := fun _ h => h
theorem Kn.bind {α β : Type} {a a' : Option α} {k k' : α → Option β} (p : Kn a a') (q : ∀ x, Kn (k x) (k' x)) : Kn (a.bind k) (a'.bind k') := by
  intro n h
  obtain ⟨x,h1,h2⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨x,p x h1,q x n h2⟩
theorem Kn.map {α β : Type} {a a' : Option α} {k : α → β} (p : Kn a a') : Kn (a.map k) (a'.map k) := by
  intro n h
  obtain ⟨x,h1,h2⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨x,p x h1,h2⟩
theorem Kn.ite {α : Type} {c : Prop} [Decidable c] {a b a' b' : Option α} (p : Kn a a') (q : Kn b b') : Kn (if c then a else b) (if c then a' else b') := by
  split <;> assumption
def KC (c c' : Call) : Prop := ∀ f xs g, Kn (c f xs g) (c' f xs g)

theorem ev_mono {c c' : Call} (h : KC c c') (o : Bool) (e : Ex) : ∀ m, Kn (ev c o e m) (ev c' o e m) := by
  have hc : ∀ f xs m, Kn (docall c f xs m) (docall c' f xs m) := fun f xs m => Kn.map (h f xs m.g)
  induction e <;> intro m <;> cases o <;> simp only [ev,both] <;> repeat' first
    | exact Kn.refl _ | exact hc _ _ _ | apply_assumption | apply Kn.map | apply Kn.ite | apply Kn.bind | intro _
theorem while_mono {a a' b b' : M} (p : ∀ m, Kn (a m) (a' m)) (q : ∀ m, Kn (b m) (b' m)) (n : Nat) : ∀ m, Kn (whileF a b n m) (whileF a' b' (n+1) m) := by
  induction n with
  | zero => intro m _ h; cases h
  | succ n ih =>
    intro m; rw [whileF,whileF]
    exact Kn.bind (p m) fun x => Kn.ite (Kn.bind (q _) fun y => ih _) (Kn.refl _)
theorem init_mono {c c' : Call} (h : KC c c') (o : Bool) (l : List (Nm × Ex)) : ∀ m, Kn (setInits c o l m) (setInits c' o l m) := by
  induction l with
  | nil => exact fun m => Kn.refl _
  | cons a l ih => obtain ⟨n,e⟩ := a; intro m; exact Kn.bind (ev_mono h o e m) fun x => ih _
theorem fn_mono (o : Bool) (k : Nat) : KC (fn o k) (fn o (k+1)) := by
  induction k with
  | zero => intro f xs g n h; cases h
  | succ k ih =>
    intro f xs g
    rw [fn,fn]
    refine Kn.bind (Kn.refl _) fun m => Kn.bind (init_mono ih o _ _) fun m => Kn.bind ?_ fun m => Kn.map (ev_mono ih o _ _)
    cases f <;> first | exact Kn.refl _ | exact while_mono (ev_mono ih o _) (ev_mono ih o _) k m
theorem fn_le {o : Bool} {k k' : Nat} (l : k ≤ k') : KC (fn o k) (fn o k') := by
  induction l with
  | refl => exact fun _ _ _ => Kn.refl _
  | step _ ih => exact fun f xs g n h => fn_mono o _ f xs g n (ih f xs g n h)
theorem cmain_le {o : Bool} {k k' : Nat} (l : k ≤ k') : Kn (cmain o k) (cmain o k') := Kn.map (ev_mono (fn_le l) o _ _)
/-- The C program has at most one value. -/
theorem CReturns.unique {o : Bool} {m n : Int} (p : CReturns o m) (q : CReturns o n) : m = n := by
  obtain ⟨f,p⟩ := p; obtain ⟨f',q⟩ := q
  exact Option.some.inj ((cmain_le (Nat.le_max_left f f') m p).symm.trans (cmain_le (Nat.le_max_right f f') n q))

/-- The contest text, read by the semantics of CSource.lean, returns exactly Loader.number, for both orders of evaluation. -/
theorem C_number (o : Bool) (n : Int) : CReturns o n ↔ n = (Loader.number : Int) := by
  have h := model_to_C BBZ.Code.beats_loader.2.1 o
  exact ⟨fun p => p.unique h,fun p => p ▸ h⟩

end CSource
#print axioms CSource.C_number
