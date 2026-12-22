-- maxilism | CC BY 4.0
import FNat

/-! The numbers in N are closed under every bound that the calculus allows. -/
set_option autoImplicit false
namespace BBZ.Free
open FiniteTypes FiniteTypes.Lev

macro "mem0" : tactic => `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
macro "mem!" t:term : tactic => `(tactic| repeat (first | exact $t | apply List.Mem.tail))

variable {k : Lev} {g b : Ctx} {A C : Form g} {Γ Δ : Hyps g}

/-- Add a numerical fact that follows from the numerical facts present. -/
theorem Refutes.know (a : Numeric g)
    (h : ∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) → (∀ a, (Form.ar a).neg ∈ Γ → ¬ a v) → a v)
    (p : Refutes (.ar a::Γ)) : Refutes Γ := by
  refine cut (A:=.ar a) p (arithmetic ?_)
  intro v pos neg
  exact neg a (.head _) (h v (fun a i => pos a (.tail _ i)) (fun a i => neg a (.tail _ i)))

theorem Refutes.natZero (x : VN g) (hz : zeroF x ∈ Γ) (hn : (isN x).neg ∈ Γ) : Refutes Γ := by
  refine dn (A:=.ex (pwr n) (.conj (progF .z) (.neg (.mem .z (.s x))))) hn ?_
  refine fresh (.head _) ?_
  refine pair (.head _) ?_
  refine pair (A:=zeroIn .z) (C:=stepIn .z) (.head _) ?_
  refine useAt (D:=.conj (zeroF .z) (.neg (.mem (.s .z) .z))) (.s x) (.head _) ?_
  refine branch (A:=zeroF (.s x)) (C:=.neg (.mem .z (.s x))) (.head _)
    (clash (A:=zeroF (.s x)) (by mem! (up_mem hz)) (.head _)) ?_
  exact dn (A:=.mem .z (.s x)) (.head _) (clash (A:=.mem .z (.s x)) (.head _) (by mem0))

theorem Refutes.natSucc (x y : VN g) (hx : isN x ∈ Γ) (hs : succF x y ∈ Γ)
    (hn : (isN y).neg ∈ Γ) : Refutes Γ := by
  refine dn (A:=.ex (pwr n) (.conj (progF .z) (.neg (.mem .z (.s y))))) hn ?_
  refine fresh (.head _) ?_
  refine pair (.head _) ?_
  refine pair (A:=zeroIn .z) (C:=stepIn .z) (.head _) ?_
  refine useAt (D:=.conj (progF .z) (.neg (.mem .z (.s (.s x))))) .z (by mem! (up_mem hx)) ?_
  refine branch (A:=progF .z) (C:=.neg (.mem .z (.s x))) (.head _)
    (clash (A:=progF .z) (by mem0) (.head _)) ?_
  refine dn (A:=.mem .z (.s x)) (.head _) ?_
  refine useAt (D:=.ex n (.conj (succF (.s .z) .z)
    (.conj (.mem (.s (.s .z)) (.s .z)) (.neg (.mem (.s (.s .z)) .z))))) (.s x)
    (show stepIn .z ∈ _ by mem0) ?_
  refine useAt (D:=.conj (succF (.s (.s x)) .z)
    (.conj (.mem (.s .z) (.s (.s x))) (.neg (.mem (.s .z) .z)))) (.s y) (.head _) ?_
  refine branch (A:=succF (.s x) (.s y)) (C:=.conj (.mem .z (.s x)) (.neg (.mem .z (.s y)))) (.head _)
    (clash (A:=succF (.s x) (.s y)) (by mem! (up_mem hs)) (.head _)) ?_
  refine branch (A:=.mem .z (.s x)) (C:=.neg (.mem .z (.s y))) (.head _)
    (clash (A:=.mem .z (.s x)) (by mem0) (.head _)) ?_
  exact dn (A:=.mem .z (.s y)) (.head _) (clash (A:=.mem .z (.s y)) (.head _) (by mem0))

/-- Every number up to φ is in N. -/
def Bd (φ : (VN g → Nat) → Nat) : Form g :=
  .neg (.ex n (.conj (.ar fun v => v .z ≤ φ (fun i => v (.s i))) (.neg (isN .z))))
theorem Bd_ren (φ : (VN g → Nat) → Nat) (ρ : Ren g b) :
    (Bd φ).ren ρ = Bd (fun v => φ (fun i => v (ρ i))) := rfl

theorem Refutes.useBd {φ : (VN g → Nat) → Nat} (y : VN g) (hb : Bd φ ∈ Γ)
    (h : ∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) → (∀ a, (Form.ar a).neg ∈ Γ → ¬ a v) → v y ≤ φ v)
    (p : Refutes (isN y::Γ)) : Refutes Γ := by
  refine know (fun v => v y ≤ φ v) h ?_
  refine useAt (D:=.conj (.ar fun v => v .z ≤ φ (fun i => v (.s i))) (.neg (isN .z))) y (.tail _ hb) ?_
  refine branch (A:=.ar fun v => v y ≤ φ v) (C:=.neg (isN y)) (.head _)
    (clash (A:=.ar fun v => v y ≤ φ v) (by mem0) (.head _)) ?_
  refine dn (A:=isN y) (.head _) (p.thin ?_)
  intro D h
  rcases List.mem_cons.mp h with rfl|h
  · mem0
  · mem! h

/-- Induction for bounds: every number up to φ(x) is in N. -/
theorem Refutes.natInd (φ : (VN (n::g) → Nat) → Nat) (x : VN g) (hx : isN x ∈ Γ)
    (base : Refutes ((isN .z).neg::(.ar fun v => v .z ≤ φ (fun i => v (.s i)))::zeroF (.s .z)::
      more n (more n Γ)))
    (step : Refutes ((isN .z).neg::(.ar fun v => v .z ≤ φ (fun i => v (.s (keepArg n n i))))::
      succF (.s (.s .z)) (.s .z)::((Bd φ).up n).up n::more n (more n (more n Γ))))
    (p : Refutes ((Bd φ).atV x::Γ)) : Refutes Γ := by
  refine cut p (ind (Bd φ) x (.tail _ hx) (.head _) ?_ ?_)
  · refine dn (A:=.ex n (.conj (.ar fun v => v .z ≤ φ (fun i => v (.s i))) (.neg (isN .z)))) (.tail _ (.head _)) ?_
    refine fresh (.head _) ?_
    refine pair (.head _) (base.thin ?_)
    intro D h
    rcases List.mem_cons.mp h with rfl|h
    · mem0
    rcases List.mem_cons.mp h with rfl|h
    · mem0
    rcases List.mem_cons.mp h with rfl|h
    · mem0
    · obtain ⟨E1,h1,rfl⟩ := List.mem_map.mp h
      obtain ⟨E2,h2,rfl⟩ := List.mem_map.mp h1
      mem! (up_mem (up_mem h2))
  · refine dn (A:=.ex n (.conj (.ar fun v => v .z ≤ φ (fun i => v (.s (keepArg n n i)))) (.neg (isN .z))))
      (.tail _ (.tail _ (.head _))) ?_
    refine fresh (.head _) ?_
    refine pair (.head _) (step.thin ?_)
    intro D h
    rcases List.mem_cons.mp h with rfl|h
    · mem0
    rcases List.mem_cons.mp h with rfl|h
    · mem0
    rcases List.mem_cons.mp h with rfl|h
    · mem0
    rcases List.mem_cons.mp h with rfl|h
    · mem0
    · obtain ⟨E1,h1,rfl⟩ := List.mem_map.mp h
      obtain ⟨E2,h2,rfl⟩ := List.mem_map.mp h1
      obtain ⟨E3,h3,rfl⟩ := List.mem_map.mp h2
      mem! (up_mem (up_mem (up_mem h3)))

/-- What the numerical facts present say about v. -/
def Facts (Γ : Hyps g) (v : VN g → Nat) : Prop :=
  (∀ a, Form.ar a ∈ Γ → a v) ∧ (∀ a, (Form.ar a).neg ∈ Γ → ¬ a v)

theorem Refutes.natLe (x y : VN g) (hx : isN x ∈ Γ) (h : ∀ v, Facts Γ v → v y ≤ v x)
    (p : Refutes (isN y::Γ)) : Refutes Γ := by
  refine natInd (fun v => v .z) x hx ?_ ?_ (useBd (φ:=fun v => v x) y (.head _) ?_ ?_)
  · refine know (fun v => v .z = 0) ?_ (natZero .z (.head _) (by mem0))
    intro v a _
    have h1 := a (fun v => v .z ≤ v (.s .z)) (by mem0)
    have h2 := a (fun v => v (.s .z) = 0) (by mem0)
    omega
  · refine cut (A:=.ar fun v => v .z ≤ v (.s (.s .z))) ?_ ?_
    · refine useBd (φ:=fun v => v (.s (.s .z))) .z (by mem0) (fun v a _ => a _ (.head _)) ?_
      exact clash (A:=isN .z) (.head _) (by mem0)
    · refine useBd (φ:=fun v => v (.s (.s .z))) (.s (.s .z)) (by mem0) (fun v _ _ => Nat.le_refl _) ?_
      refine know (fun v => v .z = v (.s (.s .z)) + 1) ?_
        (natSucc (.s (.s .z)) .z (by mem0) (.head _) (by mem0))
      intro v a nn
      have h1 := a (fun v => v .z ≤ v (.s .z)) (by mem0)
      have h2 := a (fun v => v (.s .z) = v (.s (.s .z))+1) (by mem0)
      have h3 := nn (fun v => v .z ≤ v (.s (.s .z))) (by mem0)
      omega
  · intro v a nn
    exact h v ⟨fun a' i => a a' (.tail _ i),fun a' i => nn a' (.tail _ i)⟩
  · exact p.skip

theorem Refutes.natAdd (x w y : VN g) (hx : isN x ∈ Γ) (hw : isN w ∈ Γ)
    (h : ∀ v, Facts Γ v → v y ≤ v x + v w) (p : Refutes (isN y::Γ)) : Refutes Γ := by
  refine natInd (fun v => v (.s x) + v .z) w hw ?_ ?_ (useBd (φ:=fun v => v x + v w) y (.head _) ?_ ?_)
  · refine natLe (.s (.s x)) .z (by mem! (show isN (.s (.s x)) ∈ more n (more n Γ) from up_mem (k:=n) (A:=isN (.s x)) (up_mem (k:=n) hx))) ?_ (clash (A:=isN .z) (.head _) (by mem0))
    intro v a
    have h1 := a.1 (fun v => v .z ≤ v (.s (.s x)) + v (.s .z)) (by mem0)
    have h2 := a.1 (fun v => v (.s .z) = 0) (by mem0)
    omega
  · let u : VN (n::n::n::g) := .s (.s .z)
    let x3 : VN (n::n::n::g) := .s (.s (.s x))
    refine cut (A:=.ar fun v => v .z ≤ v x3 + v u) ?_ ?_
    · refine useBd (φ:=fun v => v x3 + v u) .z (by mem0) (fun v a _ => a _ (.head _)) ?_
      exact clash (A:=isN .z) (.head _) (by mem0)
    · refine pred .z ?_
      refine useBd (φ:=fun v => v (.s x3) + v (.s u)) .z (by mem0) ?_ ?_
      · intro v a nn
        have h1 := a (fun v => v (.s .z) ≤ v (.s x3) + v (.s (.s .z))) (by mem0)
        have h2 := a (fun v => v (.s (.s .z)) = v (.s u)+1) (by mem0)
        have h4 := a (fun v => v .z = v (.s .z) - 1) (by mem0)
        omega
      · refine know (fun v => v (.s .z) = v .z + 1) ?_
          (natSucc .z (.s .z) (by mem0) (.head _) (by mem0))
        intro v a nn
        have h3 := nn (fun v => v (.s .z) ≤ v (.s x3) + v (.s u)) (by mem0)
        have h4 := a (fun v => v .z = v (.s .z) - 1) (by mem0)
        omega
  · intro v a nn
    exact h v ⟨fun a' i => a a' (.tail _ i),fun a' i => nn a' (.tail _ i)⟩
  · exact p.skip

theorem Refutes.natExp (x y : VN g) (hx : isN x ∈ Γ)
    (h : ∀ v, Facts Γ v → v y ≤ 2^(v x)) (p : Refutes (isN y::Γ)) : Refutes Γ := by
  refine natInd (fun v => 2^(v .z)) x hx ?_ ?_ (useBd (φ:=fun v => 2^(v x)) y (.head _) ?_ ?_)
  · refine zero ?_
    refine cut (A:=isN .z) ?_ (natZero .z (by mem0) (.head _))
    refine cut (A:=.ar fun v => v (.s .z) = 0) (natZero (.s .z) (.head _) (by mem0)) ?_
    refine know (fun v => v (.s .z) = v .z + 1) ?_ (natSucc .z (.s .z) (by mem0) (.head _) (by mem0))
    intro v a nn
    have h1 := a (fun v => v (.s .z) ≤ 2^(v (.s (.s .z)))) (by mem0)
    have h2 := a (fun v => v (.s (.s .z)) = 0) (by mem0)
    have h3 := nn (fun v => v (.s .z) = 0) (by mem0)
    have h4 := a (fun v => v .z = 0) (by mem0)
    rw [h2] at h1
    omega
  · let u : VN (n::n::n::g) := .s (.s .z)
    refine number (.exp (.var u)) (fun v => v .z = 2^(v (.s u))) (fun e => ⟨2^(e u),Nat.le_refl _,rfl⟩) ?_
    refine useBd (φ:=fun v => 2^(v (.s u))) .z (by mem0)
      (fun v a _ => Nat.le_of_eq (a (fun v => v .z = 2^(v (.s u))) (by mem0))) ?_
    refine natAdd .z .z (.s .z) (.head _) (.head _) ?_ (clash (A:=isN (.s .z)) (.head _) (by mem0))
    intro v a
    have h1 := a.1 (fun v => v (.s .z) ≤ 2^(v (.s (.s .z)))) (by mem0)
    have h2 := a.1 (fun v => v (.s (.s .z)) = v (.s u)+1) (by mem0)
    have h3 := a.1 (fun v => v .z = 2^(v (.s u))) (by mem0)
    rw [h2,Nat.pow_succ] at h1
    omega
  · intro v a nn
    exact h v ⟨fun a' i => a a' (.tail _ i),fun a' i => nn a' (.tail _ i)⟩
  · exact p.skip

/-! ### Terms of the numerical bounds -/
def capRen (ρ : Ren g b) : Cap g → Cap b
  | .zero => .zero
  | .var i => .var (ρ i)
  | .more a => .more (capRen ρ a)
  | .exp a => .exp (capRen ρ a)
  | .join a c => .join (capRen ρ a) (capRen ρ c)
theorem capRen_val (ρ : Ren g b) (r : Cap g) (e : VN b → Nat) :
    (capRen ρ r).val e = r.val (fun i => e (ρ i)) := by
  induction r with
  | zero => rfl
  | var => rfl
  | more _ ih => simp only [capRen,Cap.val,ih]
  | exp _ ih => simp only [capRen,Cap.val,ih]
  | join _ _ ia ib => simp only [capRen,Cap.val,ia,ib]

theorem Refutes.natCap (r : Cap g) : ∀ {b : Ctx} (ρ : Ren g b) {Γ : Hyps b} (y : VN b),
    (∀ x : VN g, isN (ρ x) ∈ Γ) → (∀ v, Facts Γ v → v y ≤ r.val (fun i => v (ρ i))) →
    Refutes (isN y::Γ) → Refutes Γ := by
  have grow : ∀ (a : Cap g), (∀ {b : Ctx} (ρ : Ren g b) {Γ : Hyps b} (y : VN b),
      (∀ x : VN g, isN (ρ x) ∈ Γ) → (∀ v, Facts Γ v → v y ≤ a.val (fun i => v (ρ i))) →
      Refutes (isN y::Γ) → Refutes Γ) → ∀ {b : Ctx} (ρ : Ren g b) {Γ : Hyps b} (y : VN b),
      (∀ x : VN g, isN (ρ x) ∈ Γ) → (∀ v, Facts Γ v → v y ≤ 2^(a.val (fun i => v (ρ i)))) →
      Refutes (isN y::Γ) → Refutes Γ := by
    intro a ih b ρ Γ y hN h p
    refine know (fun v => v y ≤ 2^(a.val (fun i => v (ρ i)))) (fun v a b => h v ⟨a,b⟩) ?_
    refine number (capRen ρ a) (fun v => v .z = a.val (fun i => v (.s (ρ i))))
      (fun e => ⟨_,Nat.le_refl _,capRen_val ρ a e⟩) ?_
    refine ih (fun v => .s (ρ v)) .z (fun x => by mem! (up_mem (hN x)))
      (fun v q => Nat.le_of_eq (q.1 (fun v => v .z = a.val (fun i => v (.s (ρ i)))) (by mem0))) ?_
    refine natExp .z (.s y) (.head _) ?_ ?_
    · intro v q
      have h1 : v .z = a.val (fun i => v (.s (ρ i))) :=
        q.1 (fun v => v .z = a.val (fun i => v (.s (ρ i)))) (by mem0)
      have h2 : v (.s y) ≤ 2^(a.val (fun i => v (.s (ρ i)))) :=
        q.1 (fun v => v (.s y) ≤ 2^(a.val (fun i => v (.s (ρ i))))) (by mem0)
      rw [h1]; exact h2
    · refine (p.ren (wk n)).thin ?_
      intro D' h'
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h'
      rcases List.mem_cons.mp hD with rfl|hD
      · exact .head _
      · mem! (up_mem hD)
  induction r with
  | zero =>
    intro b ρ Γ y _ h p
    refine cut p (know (fun v => v y = 0) ?_ (natZero y (.head _) (by mem0)))
    intro v a nn
    have := h v ⟨fun a' i => a a' (.tail _ i),fun a' i => nn a' (.tail _ i)⟩
    exact Nat.le_zero.mp this
  | var i => intro b ρ Γ y hN h p; exact natLe (ρ i) y (hN i) h p
  | more a ih =>
    intro b ρ Γ y hN h p
    exact grow a ih ρ y hN (fun v q => Nat.le_trans (h v q) Nat.lt_two_pow_self) p
  | exp a ih => intro b ρ Γ y hN h p; exact grow a ih ρ y hN h p
  | join a c ia ic =>
    intro b ρ Γ y hN h p
    refine cut (A:=.ar fun v => v y ≤ a.val (fun i => v (ρ i))) ?_ ?_
    · exact ia ρ y (fun x => .tail _ (hN x)) (fun v q => q.1 _ (.head _)) p.skip
    · refine ic ρ y (fun x => .tail _ (hN x)) ?_ p.skip
      intro v q
      have h1 := h v ⟨fun a' i => q.1 a' (.tail _ i),fun a' i => q.2 a' (.tail _ i)⟩
      have h2 := q.2 _ (.head _)
      simp only [Cap.val] at h1
      omega
end BBZ.Free
