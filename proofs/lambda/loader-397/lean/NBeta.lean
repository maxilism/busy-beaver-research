-- maxilism | CC BY 4.0 for original contributions
import Head

/-! Beta reduction on the de Bruijn terms `E`, size in bits, and uniqueness of
    normal forms (Church-Rosser by parallel reduction and complete development).
    Independent of any particular term. The construction this serves is
    hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Beta
open BBZ.Head
open BBZ.Head.E

/-- Bits: 2 for a lambda, 2 for an application, j+2 for the index j. -/
def size : E → Nat
  | .var j => j+2
  | .ap p q => size p + size q + 2
  | .lam p => size p + 2

/-- All indices point to one of the binders inside t or to one of n outer ones. -/
def closedAt (n : Nat) : E → Bool
  | .var j => decide (j < n)
  | .ap p q => closedAt n p && closedAt n q
  | .lam p => closedAt (n+1) p
/-- No free variables. -/
def Closed (t : E) : Prop := closedAt 0 t = true

/-! ### Substitution -/
def upr (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => r j + 1
def ren (r : Nat → Nat) : E → E
  | .var j => .var (r j)
  | .ap p q => .ap (ren r p) (ren r q)
  | .lam p => .lam (ren (upr r) p)
/-- A substitution moved under one binder. -/
def ups (s : Nat → E) : Nat → E
  | 0 => .var 0
  | j+1 => ren Nat.succ (s j)
def sub (s : Nat → E) : E → E
  | .var j => s j
  | .ap p q => .ap (sub s p) (sub s q)
  | .lam p => .lam (sub (ups s) p)
def cons (q : E) (s : Nat → E) : Nat → E
  | 0 => q
  | j+1 => s j
/-- p with q for the index 0. The other indices go down by one. -/
def inst (p q : E) : E := sub (cons q .var) p

-- Checks of the definition: no capture under a binder, and free indices go down by one.
example : inst (.lam (.var 1)) (.var 3) = .lam (.var 4) := rfl
example : inst (.lam (.ap (.var 0) (.var 2))) (.var 3) = .lam (.ap (.var 0) (.var 1)) := rfl
example : inst (.ap (.var 5) (.var 0)) (.lam (.var 0)) = .ap (.var 4) (.lam (.var 0)) := rfl

/-- One beta step, anywhere in the term. -/
inductive Beta : E → E → Prop where
  | beta (p q) : Beta (.ap (.lam p) q) (inst p q)
  | left {p p'} (q) : Beta p p' → Beta (.ap p q) (.ap p' q)
  | right (p) {q q'} : Beta q q' → Beta (.ap p q) (.ap p q')
  | under {p p'} : Beta p p' → Beta (.lam p) (.lam p')
/-- Many steps, possibly none. -/
inductive Reds : E → E → Prop where
  | refl (t) : Reds t t
  | step {t u v} : Beta t u → Reds u v → Reds t v
def Normal (t : E) : Prop := ∀ u, ¬Beta t u

variable {s s' : Nat → E} {r r' : Nat → Nat} {t u v p p' q q' : E}

theorem ren_ext (t : E) : ∀ {r r' : Nat → Nat}, (∀ j, r j = r' j) → ren r t = ren r' t := by
  induction t with
  | var j => intro r r' h; simp only [ren,h]
  | ap p q ih jh => intro r r' h; simp only [ren,ih h,jh h]
  | lam p ih =>
    intro r r' h
    simp only [ren]
    rw [ih (r:=upr r) (r':=upr r')]
    intro j; cases j with
    | zero => rfl
    | succ j => simp only [upr,h]
theorem sub_ext (t : E) : ∀ {s s' : Nat → E}, (∀ j, s j = s' j) → sub s t = sub s' t := by
  induction t with
  | var j => intro s s' h; exact h j
  | ap p q ih jh => intro s s' h; simp only [sub,ih h,jh h]
  | lam p ih =>
    intro s s' h
    simp only [sub]
    rw [ih (s:=ups s) (s':=ups s')]
    intro j; cases j with
    | zero => rfl
    | succ j => simp only [ups,h]
theorem sub_var (t : E) : sub .var t = t := by
  induction t with
  | var j => rfl
  | ap p q ih jh => simp only [sub,ih,jh]
  | lam p ih =>
    simp only [sub]
    rw [sub_ext p (s:=ups .var) (s':=.var),ih]
    intro j; cases j <;> rfl
theorem ren_ren (t : E) : ∀ (r r' : Nat → Nat), ren r (ren r' t) = ren (fun j => r (r' j)) t := by
  induction t with
  | var j => intro r r'; rfl
  | ap p q ih jh => intro r r'; simp only [ren,ih,jh]
  | lam p ih =>
    intro r r'
    simp only [ren,ih]
    rw [ren_ext p]
    intro j; cases j <;> rfl
theorem sub_ren (t : E) : ∀ (s : Nat → E) (r : Nat → Nat),
    sub s (ren r t) = sub (fun j => s (r j)) t := by
  induction t with
  | var j => intro s r; rfl
  | ap p q ih jh => intro s r; simp only [ren,sub,ih,jh]
  | lam p ih =>
    intro s r
    simp only [ren,sub,ih]
    rw [sub_ext p]
    intro j; cases j <;> rfl
theorem ren_sub (t : E) : ∀ (r : Nat → Nat) (s : Nat → E),
    ren r (sub s t) = sub (fun j => ren r (s j)) t := by
  induction t with
  | var j => intro r s; rfl
  | ap p q ih jh => intro r s; simp only [ren,sub,ih,jh]
  | lam p ih =>
    intro r s
    simp only [ren,sub,ih]
    rw [sub_ext p]
    intro j; cases j with
    | zero => rfl
    | succ j => simp only [ups,ren_ren]; exact ren_ext _ fun _ => rfl
theorem sub_sub (t : E) : ∀ (s s' : Nat → E),
    sub s (sub s' t) = sub (fun j => sub s (s' j)) t := by
  induction t with
  | var j => intro s s'; rfl
  | ap p q ih jh => intro s s'; simp only [sub,ih,jh]
  | lam p ih =>
    intro s s'
    simp only [sub,ih]
    rw [sub_ext p]
    intro j; cases j with
    | zero => rfl
    | succ j => simp only [ups,sub_ren,ren_sub]
theorem inst_ups (s : Nat → E) (p q : E) : inst (sub (ups s) p) q = sub (cons q s) p := by
  rw [inst,sub_sub]
  apply sub_ext; intro j
  cases j with
  | zero => rfl
  | succ j => simp only [ups,sub_ren,cons]; exact sub_var _
theorem sub_inst (s : Nat → E) (p q : E) : sub s (inst p q) = inst (sub (ups s) p) (sub s q) := by
  rw [inst_ups,inst,sub_sub]
  apply sub_ext; intro j; cases j <;> rfl
theorem ren_inst (r : Nat → Nat) (p q : E) : ren r (inst p q) = inst (ren (upr r) p) (ren r q) := by
  rw [inst,inst,ren_sub,sub_ren]
  apply sub_ext; intro j; cases j <;> rfl

/-! ### Many steps -/
theorem Reds.one (h : Beta t u) : Reds t u := .step h (.refl _)
theorem Reds.trans (h : Reds t u) (k : Reds u v) : Reds t v := by
  induction h with
  | refl => exact k
  | step a _ ih => exact .step a (ih k)
theorem Reds.left (h : Reds p p') (q : E) : Reds (.ap p q) (.ap p' q) := by
  induction h with
  | refl => exact .refl _
  | step a _ ih => exact .step (.left q a) ih
theorem Reds.right (p : E) (h : Reds q q') : Reds (.ap p q) (.ap p q') := by
  induction h with
  | refl => exact .refl _
  | step a _ ih => exact .step (.right p a) ih
theorem Reds.under (h : Reds p p') : Reds (.lam p) (.lam p') := by
  induction h with
  | refl => exact .refl _
  | step a _ ih => exact .step (.under a) ih
theorem Normal.stays (h : Normal t) (k : Reds t u) : t = u := by
  cases k with
  | refl => rfl
  | step a _ => exact (h _ a).elim

/-! ### Uniqueness of normal forms -/
inductive Par : E → E → Prop where
  | var (j) : Par (.var j) (.var j)
  | ap {a a' b b' : E} : Par a a' → Par b b' → Par (.ap a b) (.ap a' b')
  | lam {a a' : E} : Par a a' → Par (.lam a) (.lam a')
  | beta {a a' b b' : E} : Par a a' → Par b b' → Par (.ap (.lam a) b) (inst a' b')

theorem Par.refl (t : E) : Par t t := by
  induction t with
  | var j => exact .var j
  | ap _ _ a b => exact .ap a b
  | lam _ a => exact .lam a
theorem Beta.par (h : Beta t u) : Par t u := by
  induction h with
  | beta p q => exact .beta (.refl _) (.refl _)
  | left q _ a => exact .ap a (.refl _)
  | right p _ a => exact .ap (.refl _) a
  | under _ a => exact .lam a
theorem Par.reds (h : Par t u) : Reds t u := by
  induction h with
  | var j => exact .refl _
  | ap _ _ a b => exact (a.left _).trans (b.right _)
  | lam _ a => exact a.under
  | beta _ _ a b => exact ((a.under.left _).trans (b.right _)).trans (.one (.beta _ _))
theorem Par.renamed (h : Par t u) : ∀ r, Par (ren r t) (ren r u) := by
  induction h with
  | var j => intro r; exact .var _
  | ap _ _ a b => intro r; exact .ap (a r) (b r)
  | lam _ a => intro r; exact .lam (a _)
  | beta _ _ a b => intro r; rw [ren_inst]; exact .beta (a _) (b _)
theorem Par.subst (h : Par t u) : ∀ {s s' : Nat → E}, (∀ j, Par (s j) (s' j)) →
    Par (sub s t) (sub s' u) := by
  have up : ∀ {s s' : Nat → E}, (∀ j, Par (s j) (s' j)) → ∀ j, Par (ups s j) (ups s' j) := by
    intro s s' k j; cases j with
    | zero => exact .var 0
    | succ j => exact (k j).renamed _
  induction h with
  | var j => intro s s' k; exact k j
  | ap _ _ a b => intro s s' k; exact .ap (a k) (b k)
  | lam _ a => intro s s' k; exact .lam (a (up k))
  | beta _ _ a b => intro s s' k; rw [sub_inst]; exact .beta (a (up k)) (b k)
theorem Par.insts (h : Par p p') (k : Par q q') : Par (inst p q) (inst p' q') :=
  h.subst fun j => by cases j with
    | zero => exact k
    | succ j => exact .var j

/-- All redexes of t contracted at once. -/
def full : E → E
  | .var j => .var j
  | .lam p => .lam (full p)
  | .ap (.lam p) q => inst (full p) (full q)
  | .ap (.var j) q => .ap (.var j) (full q)
  | .ap (.ap p p') q => .ap (full (.ap p p')) (full q)
theorem Par.dev (h : Par t u) : Par u (full t) := by
  induction h with
  | var j => exact .var j
  | lam _ a => exact .lam a
  | beta _ _ a b => exact a.insts b
  | @ap p p' q q' h _ a b =>
    cases p with
    | var j => exact .ap a b
    | ap _ _ => exact .ap a b
    | lam p =>
      cases h with
      | lam h => cases a with | lam a => exact .beta a b

theorem strip (h : Reds t v) : ∀ {u}, Par t u → ∃ w, Reds u w ∧ Par v w := by
  induction h with
  | refl => intro u k; exact ⟨u,.refl _,k⟩
  | step a _ ih =>
    intro u k
    obtain ⟨w,x,y⟩ := ih a.par.dev
    exact ⟨w,k.dev.reds.trans x,y⟩
/-- Church-Rosser. -/
theorem confluent (h : Reds t u) : ∀ {v}, Reds t v → ∃ w, Reds u w ∧ Reds v w := by
  induction h with
  | refl => intro v k; exact ⟨v,k,.refl _⟩
  | step a _ ih =>
    intro v k
    obtain ⟨w,x,y⟩ := strip k a.par
    obtain ⟨z,x',y'⟩ := ih x
    exact ⟨z,x',y.reds.trans y'⟩
theorem normal_unique (h : Reds t u) (a : Normal u) (k : Reds t v) (b : Normal v) : u = v := by
  obtain ⟨w,x,y⟩ := confluent h k
  rw [a.stays x,b.stays y]

/-! ### Numerals -/
/-- `f (f (… x))` with n f's, where f is the index 1 and x the index 0. -/
def tower : Nat → E
  | 0 => .var 0
  | n+1 => .ap (.var 1) (tower n)
/-- `λf. λx. f^n x`. -/
def church (n : Nat) : E := .lam (.lam (tower n))
theorem tower_size (n) : size (tower n) = 5*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tower,size,ih]; omega
theorem church_size (n) : size (church n) = 5*n+6 := by
  simp only [church,size,tower_size]

theorem normal_var (j) : Normal (.var j) := fun _ h => nomatch h
theorem normal_head (j) (h : Normal t) : Normal (.ap (.var j) t) := by
  intro u k
  cases k with
  | left _ a => cases a
  | right _ a => exact h _ a
theorem normal_lam (h : Normal t) : Normal (.lam t) := by
  intro u k
  cases k with | under a => exact h _ a
theorem church_normal (n) : Normal (church n) := by
  refine normal_lam (normal_lam ?_)
  induction n with
  | zero => exact normal_var _
  | succ n ih => exact normal_head _ ih
end BBZ.Beta
#print axioms BBZ.Beta.normal_unique
