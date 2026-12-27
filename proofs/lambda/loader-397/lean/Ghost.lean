-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Driver
/- Virtual labels. Adapted from hzyhhzy's Values, Prescription and Access.
   Each return supplies a disjoint renaming certificate. -/
set_option autoImplicit false
namespace BBZ.DOne.Ghost
open Driver (birth)
noncomputable section
open Classical

/-- Label x at formal level k, without requiring a native at that level. -/
inductive Use (o : Nat) : Tab → Nat → Nat → Prop where
  | pure {k T} (l : k < o) : Use o T (birth o k) k
  | sub {t T x k} (b : t ∈ T) (u : Use o t.src x k) : Use o T x k
  | image {t T x k} (b : t ∈ T) (u : Use o t.src x k) : Use o T (t.f x) k

variable {o r k h n x : Nat} {T P D : Tab} {α β : Val} {t : Row} {u : Nat → Nat}

def Split (o : Nat) (T : Tab) (t : Row) (r : Nat) (u : Nat → Nat) :=
  ∃ d : Nat → Nat, ∀ ⦃x k⦄, Use o T x k →
    (r < k ∧ k < o ∧ x = birth o k ∧ u x = x) ∨
    (k < r ∧ Use o t.src (u x) k ∧ t.f (u x) = x) ∨
    (¬Use o t.src (u x) k ∧ d (u x) = x)

inductive Child (o : Nat) : Node → Node → Prop where
  | ret {T : Tab} {t : Row} {r h : Nat} {u : Nat → Nat} (b : t ∈ T) (l : r < o)
      (fix : t.f (birth o r) = birth o r) (s : Split o T t r u) :
      Child o ⟨t.k,glue t.src T u⟩ ⟨h+1,T⟩
  | grow {T : Tab} {h : Nat} : Child o ⟨h,put h T⟩ ⟨h+1,T⟩

abbrev Good (o : Nat) (s : Node) := Acc (Child o) s

def piece (o r : Nat) (T : Tab) (α : Val) : Lower r :=
  fun k _ x => if Use o T x k then α x k else emptyBox k

def Tr (o : Nat) (S : Node) (α : Val) :=
  ∀ r, r < o → holds (α (birth o r) r) S (piece o r S.tab α)

def Checks (o : Nat) (t : Row) (α : Val) :=
  Good o ⟨t.k,t.src⟩ ∧ Tr o ⟨t.k,t.src⟩ (α ∘ t.f)

theorem Checks.change (c : Checks o t α)
    (eq : ∀ ⦃x k⦄, Use o t.src x k → α (t.f x) k = β (t.f x) k) : Checks o t β := by
  refine ⟨c.1,?_⟩
  intro r hr
  have p : piece o r t.src (α ∘ t.f) = piece o r t.src (β ∘ t.f) := by
    funext k l x
    unfold piece
    split
    · exact eq (by assumption)
    · rfl
  have e := c.2 r hr
  simp only [Function.comp_apply] at e ⊢
  rw [←eq (.pure hr),←p]; exact e

def Kept (o r : Nat) (α β : Val) :=
  ∀ ⦃k⦄, r < k → k < o → α (birth o k) k = β (birth o k) k

def Permitted (o : Nat) (T : Tab) (r : Nat) (t : Row) :=
  ∀ ⦃x k⦄, Use o t.src x k → Use o T (t.f x) k →
    (r < k ∧ k < o ∧ t.f x = birth o k) ∨ k < r

def pin (o r : Nat) (α : Val) : Obj r := makeObj fun S z =>
  ∀ (A : Tab), (∀ a ∈ A, Permitted o S.tab r a) → ∀ β, Kept o r α β →
    piece o r S.tab β = z → (∀ a ∈ A, Checks o a β) → Good o ⟨S.ht,S.tab ++ A⟩

theorem pin_eq (e : Kept o r α β) : pin o r α = pin o r β := by
  have q (γ : Val) : Kept o r α γ = Kept o r β γ := by
    apply propext
    exact ⟨fun f _ l b => (e l b).symm.trans (f l b), fun f _ l b => (e l b).trans (f l b)⟩
  simp only [pin,q]

structure Correct (o : Nat) (T : Tab) (α : Val) : Prop where
  pass : ∀ t ∈ T, Checks o t α
  virt : ∀ r, r < o → α (birth o r) r = pin o r α

theorem empty (o : Nat) : ∃ α, Correct o [] α := by
  have build (d : Nat) (ld : d ≤ o) : ∃ α : Val,
      ∀ r, o-d ≤ r → r < o → α (birth o r) r = pin o r α := by
    induction d with
    | zero => exact ⟨fun _ => emptyBox, fun r l h => by omega⟩
    | succ d ih =>
      obtain ⟨α,a⟩ := ih (by omega)
      let β : Val := fun x k => if k = o-(d+1) then pin o k α else α x k
      refine ⟨β,?_⟩
      intro r l h
      have kept : Kept o r α β := by
        intro k kk _
        exact (ite_eq_right (show k ≠ o-(d+1) by omega)).symm
      rw [←pin_eq kept]
      unfold β
      split
      · rfl
      · exact a r (by omega) h
  obtain ⟨α,a⟩ := build o (Nat.le_refl o)
  exact ⟨α,⟨fun _ m => (nomatch m), fun r => a r (by omega)⟩⟩

theorem Correct.trace (c : Correct o T α)
    (done : ∀ {D γ}, Correct o D γ → Good o ⟨h,D⟩) : Tr o ⟨h,T⟩ α := by
  intro r l
  rw [c.virt r l,pin,holds_make]
  intro A perm β pre eq checks
  let γ : Val := fun y k => if Use o T y k then α y k else β y k
  have old (x k) (b : Use o T x k) : γ x k = α x k := ite_eq_left b
  change piece o r T β = piece o r T α at eq
  apply done (γ:=γ)
  constructor
  · intro a ma
    rcases List.mem_append.mp ma with m|m
    · exact (c.pass a m).change fun _ _ e => (old _ _ (.image m e)).symm
    apply (checks _ m).change
    intro x k e
    by_cases b : Use o T (a.f x) k
    · rw [old _ _ b]
      rcases perm a m e b with ⟨sm,lt,u⟩|lt
      · rw [u]; exact (pre sm lt).symm
      · simpa only [piece,b,ite_true] using congrFun (congrFun (congrFun eq k) lt) (a.f x)
    · exact (ite_eq_right b).symm
  · intro j lj
    have kept : Kept o j α γ := fun _ _ l => (old _ _ (.pure l)).symm
    rw [old _ _ (.pure lj),c.virt _ lj,pin_eq kept]

theorem Correct.back (c : Correct o T α) (b : t ∈ T) (l : r < o)
    (fix : t.f (birth o r) = birth o r) (s : Split o T t r u) :
    Good o ⟨t.k,glue t.src T u⟩ := by
  obtain ⟨d,sp⟩ := s
  have val := (c.pass t b).2 r l
  simp only [Function.comp_apply,fix,c.virt r l,pin,holds_make] at val
  let β : Val := fun x k => if Use o t.src x k then
    (if k < r then α (t.f x) k else α x k) else α (d x) k
  have shift (y k) (e : Use o T y k) : β (u y) k = α y k := by
    rcases sp e with ⟨a,b,f,g⟩|⟨a,b,f⟩|⟨a,g⟩
    · rw [g,f]; simp only [β,Use.pure b,ite_true,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt a))]
    · simp only [β,a,b,f,ite_true]
    · simp only [β,ite_eq_right a,g]
  apply val (T.map (Row.shift u)) _ β
  · intro k gt lt
    simp only [β,Use.pure lt,ite_true,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt))]
  · funext k lt y
    change (if Use o t.src y k then β y k else _) = (if Use o t.src y k then _ else _)
    split
    · rename_i h; simp only [β,h,lt,ite_true,Function.comp_apply]
    · rfl
  · intro a ma
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ma
    constructor
    · exact (c.pass _ ha).1
    · have e : Checks o a (β ∘ u) := (c.pass a ha).change fun x k z => (shift _ _ (.image ha z)).symm
      exact e.2
  · intro a ma
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ma
    intro x k e m
    change Use o a.src x k at e
    change Use o t.src (u (a.f x)) k at m
    rw [shift_f,Function.comp_apply]
    rcases sp (.image ha e) with ⟨l,h,q,z⟩|⟨l,_⟩|⟨notm,_⟩
    · exact .inl ⟨l,h,z.trans q⟩
    · exact .inr l
    · exact (notm m).elim

theorem upper (o h : Nat) : ∀ {T α}, Correct o T α → Good o ⟨h,T⟩ ∧ Tr o ⟨h,T⟩ α := by
  induction h with
  | zero =>
    have done {T α} (_ : Correct o T α) : Good o ⟨0,T⟩ := by
      constructor; intro _ e; cases e
    intro _ _ c; exact ⟨done c,c.trace @done⟩
  | succ h ih =>
    have done {T α} (c : Correct o T α) : Good o ⟨h+1,T⟩ := by
      constructor; intro _ e; cases e with
      | ret b l f s => exact c.back b l f s
      | grow =>
        have p : Correct o (put h T) α := by
          refine ⟨?_,c.virt⟩
          intro t ht
          rcases List.mem_append.mp ht with m|m
          · exact c.pass t m
          rw [List.mem_singleton.mp m]; exact ih c
        exact (ih p).1
    intro _ _ c; exact ⟨done c,c.trace @done⟩

theorem root_good (o h : Nat) : Good o ⟨h,[]⟩ := by
  obtain ⟨_,c⟩ := empty o
  exact (upper o h c).1

#print axioms root_good
end
end BBZ.DOne.Ghost
