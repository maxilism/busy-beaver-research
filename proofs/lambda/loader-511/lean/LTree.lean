-- maxilism | CC BY 4.0
import Loader

/-! The same program on syntax trees instead of numbers, and the calculus whose judgements it lists.
    `enc` is Loader's coding of terms. `Rcd c Γ t T`: Γ ⊢ t : T is derivable by c rules (every rule applied
    counts, also in shared parts). The proof method these files serve is hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace Loader
open FiniteTypes

/-- PI = 0, LAMBDA = 1, APPLY = 2, STAR = 7, BOX = 14, VAR(n) = 9 + 4n. `cod` never occurs in Loader's terms. -/
def enc : Tm → Nat
  | .star => 7
  | .box => 14
  | .var i => 9+4*i
  | .app a b => pair 2 (pair (enc a) (enc b))
  | .lam a b => pair 1 (pair (enc a) (enc b))
  | .pi a b => pair 0 (pair (enc a) (enc b))
  | .cod _ _ => 0
/-- The empty context is 0, and Γ,A is Pair (A, Γ). -/
def encs : List Tm → Nat
  | [] => 0
  | A::Γ => pair (enc A) (encs Γ)

/-- Subst and Apply on trees: replace variable k by u, lower the variables above k, normalize. -/
def trun : Nat → (Nat × Tm × Tm) ⊕ (Tm × Tm) → Option Tm
  | 0, _ => none
  | _+1, .inl (_,_,.star) => some .star
  | _+1, .inl (_,_,.box) => some .box
  | _+1, .inl (k,u,.var i) => some (if i = k then u else .var (if i > k then i-1 else i))
  | f+1, .inl (k,u,.app a b) => do trun f (.inr (← trun f (.inl (k,u,a)),← trun f (.inl (k,u,b))))
  | f+1, .inl (k,u,.lam a b) => do return .lam (← trun f (.inl (k,u,a))) (← trun f (.inl (k+1,u.up,b)))
  | f+1, .inl (k,u,.pi a b) => do return .pi (← trun f (.inl (k,u,a))) (← trun f (.inl (k+1,u.up,b)))
  | _+1, .inl (_,_,.cod _ _) => none
  | f+1, .inr (.lam _ b,x) => trun f (.inl (0,x,b))
  | _+1, .inr (y,x) => some (.app y x)
def tsubst (f : Nat) (u t : Tm) : Option Tm := trun f (.inl (0,u,t))
def tapply (f : Nat) (t u : Tm) : Option Tm := trun f (.inr (t,u))

/-- One entry of `accumulate`. During the while loop, the local variables of Derive. -/
structure Row where
  xx : Nat
  ctx : List Tm
  term : Tm
  type : Tm
  deriving DecidableEq, Repr
def Row.code (r : Row) : Nat := pair (enc r.term) (pair (enc r.type) (pair r.xx (encs r.ctx)))
def sort (t : Tm) : Bool := t = .star ∨ t = .box
def ttwo (f : Nat) (r s : Row) : Option Row := do
  if s.ctx ≠ r.ctx then return s
  let s ← (match s.type with
    | .pi A B => if A = r.type then do
        if s.xx/2%2 = 0 then return {s with xx := s.xx/2}
        return ⟨s.xx/2,s.ctx,← tapply f s.term r.term,← tsubst f r.term B⟩
      else some s
    | _ => some s)
  if sort r.type ∧ s.xx/2%2 = 1 then return ⟨s.xx/2,r.term::s.ctx,s.term.up,s.type.up⟩
  else return {s with xx := s.xx/2}
def tbind (s : Row) : Row :=
  match s.ctx with
  | [] => s
  | A::Γ =>
    if s.xx/2%2 = 0 then {s with xx := s.xx/2}
    else if sort s.type = false ∨ s.xx/2/2%2 = 1 then ⟨s.xx/2/2,Γ,.lam A s.term,.pi A s.type⟩
    else ⟨s.xx/2/2,Γ,.pi A s.term,s.type⟩
def tvar (s : Row) : Row :=
  if sort s.type ∧ s.xx/2%2 = 1 then ⟨s.xx/2,s.term::s.ctx,.var 0,s.term.up⟩ else {s with xx := s.xx/2}
/-- The newest entry made by Derive (xx), with its while loop; f bounds the recursion and the fuel of Subst. -/
def row : Nat → Nat ⊕ Row → Option Row
  | 0, _ => none
  | f+1, .inl xx => row f (.inr ⟨xx,[],.star,.box⟩)
  | f+1, .inr s => do
    if s.xx/2%2 = 0 then return {s with xx := s.xx/2}
    let r ← row f (.inl (s.xx/2))
    row f (.inr (tvar (tbind (← ttwo f r {s with xx := r.xx}))))
/-- All entries made by Derive (xx), newest first. -/
def rows : Nat → List Row → Nat ⊕ Row → Option (List Row)
  | 0, _, _ => none
  | f+1, l, .inl xx => rows f l (.inr ⟨xx,[],.star,.box⟩)
  | f+1, l, .inr s => do
    let l ← if s.xx = 0 then some l else rows f l (.inl (s.xx-1))
    if s.xx/2%2 = 0 then return {s with xx := s.xx/2}::l
    match ← rows f l (.inl (s.xx/2)) with
    | [] => none
    | r::l => rows f (r::l) (.inr (tvar (tbind (← ttwo f r {s with xx := r.xx}))))
def codes : List Row → Nat
  | [] => 0
  | r::l => pair r.code (codes l)

/-- Loader's calculus of constructions, with costs. Terms and types are normalized at once. -/
inductive Rcd : Nat → List Tm → Tm → Tm → Prop where
  | ax : Rcd 1 [] .star .box
  | app {n m : Nat} {Γ : List Tm} {t u A B t' T' : Tm} :
      Rcd n Γ t (.pi A B) → Rcd m Γ u A → NF (.app t u) t' → NF (B.inst u) T' → Rcd (n+m+1) Γ t' T'
  | weak {n m : Nat} {Γ : List Tm} {t T A s : Tm} :
      Rcd n Γ t T → Rcd m Γ A s → sort s = true → Rcd (n+m+1) (A::Γ) t.up T.up
  | lam {n : Nat} {Γ : List Tm} {A t T : Tm} : Rcd n (A::Γ) t T → Rcd (n+1) Γ (.lam A t) (.pi A T)
  | pi {n : Nat} {Γ : List Tm} {A t s : Tm} : Rcd n (A::Γ) t s → sort s = true → Rcd (n+1) Γ (.pi A t) s
  | var {n : Nat} {Γ : List Tm} {t s : Tm} : Rcd n Γ t s → sort s = true → Rcd (n+1) (t::Γ) (.var 0) t.up
end Loader
