-- maxilism | CC BY 4.0
import LTree
import Bound

/-! From Loader's judgements to the typing system J: classes, erasure of types to constructors (`er`), and the
    type that J gives to a term (`jd`). Everything is a function, so it can be run on Loader's records.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Loader

/-- Skeletons of kinds. `ob a`: a constructor that takes an object and ignores it. -/
inductive Sk where
  | st
  | ar (a b : Sk)
  | ob (a : Sk)
  deriving DecidableEq
@[reducible] def Sk.er : Sk → Kind
  | .st => .st
  | .ar a b => .ar a.er b.er
  | .ob a => a.er
/-- Classes of the variables of a context: `none` for an object, `some σ` for a constructor of kind σ. -/
abbrev Cl := List (Option Sk)
/-- The kinds of the constructor variables. -/
@[reducible] def gk : Cl → List Kind
  | [] => []
  | none::e => gk e
  | some σ::e => σ.er::gk e
/-- The class of variable i, and its place among the constructor variables. -/
def look : (e : Cl) → Nat → Option ((σ : Sk) × CV (gk e) σ.er)
  | [], _ => none
  | none::_, 0 => none
  | some σ::_, 0 => some ⟨σ,.z⟩
  | none::e, i+1 => look e i
  | some _::e, i+1 => (look e i).map fun ⟨σ,X⟩ => ⟨σ,.s X⟩

/-- What a raw term denotes. `con σ C`: a type (σ = st) or type constructor, with value C. `knd σ K`: a kind; an
    inhabitant with value F has the type K[F] in J. -/
inductive Out (G : List Kind) where
  | con (σ : Sk) (C : Con G σ.er)
  | knd (σ : Sk) (K : Con (σ.er::G) .st)

variable {G : List Kind}
/-- Π (x:A). K, A a type: inhabitants are the functions from CA to K. -/
def kob (CA : Con G .st) {κ : Kind} (K : Con (κ::G) .st) : Con (κ::G) .st := .fn false (CA.wk κ) K
/-- Moves K[z] to K[X], where X is a new variable below z. -/
def underR {a κ : Kind} : CRen (a::G) (a::κ::G)
  | _, .z => .z
  | _, .s X => .s (.s X)
/-- Moves K[z] to K[z X]. -/
def appS (a b : Kind) : CSub (b::a::G) (a::.ar a b::G)
  | _, .z => .app (.var (.s .z)) (.var .z)
  | _, .s .z => .var .z
  | _, .s (.s X) => .var (.s (.s X))
/-- Π (X:A). K, A a kind: inhabitants F map every X and every raw term of type KA[X] to K[F X]. -/
def kar {a b : Kind} (KA : Con (a::G) .st) (K : Con (b::a::G) .st) : Con (.ar a b::G) .st :=
  .all a (.fn false (KA.ren underR) (K.sub (appS a b)))

/-- The denotation of a raw term; `none` for objects and for terms that are not well formed. -/
def er : (e : Cl) → Tm → Option (Out (gk e))
  | _, .star => some (.knd .st (.el (.var .z)))
  | _, .box => none
  | e, .var i => (look e i).map fun ⟨σ,X⟩ => .con σ (.var X)
  | e, .app t u => match er e t with
    | some (.con (.ob σ) C) => some (.con σ C)
    | some (.con (.ar σ1 σ2) C) => match er e u with
      | some (.con σ D) => if h : σ = σ1 then some (.con σ2 (.app C (h ▸ D))) else none
      | _ => none
    | _ => none
  | e, .lam A t => match er e A with
    | some (.con .st _) => match er (none::e) t with
      | some (.con σ C) => some (.con (.ob σ) C)
      | _ => none
    | some (.knd σ _) => match er (some σ::e) t with
      | some (.con τ C) => some (.con (.ar σ τ) (.lam C))
      | _ => none
    | _ => none
  | e, .pi A t => match er e A with
    | some (.con .st CA) => match er (none::e) t with
      | some (.con .st CB) => some (.con .st (.fn false CA CB))
      | some (.knd σ K) => some (.knd (.ob σ) (kob CA K))
      | _ => none
    | some (.knd σ KA) => match er (some σ::e) t with
      | some (.con .st CB) => some (.con .st (.all σ.er (.fn false KA CB)))
      | some (.knd τ K) => some (.knd (.ar σ τ) (kar KA K))
      | _ => none
    | _ => none
  | _, .cod _ _ => none

/-- The type in J of a raw term t with t : T. Objects have the value of T; constructors K[F]; kinds, whose type is □,
    the intersection over F of the type codes of K[F]. Last case: functions into □, which Loader's lambda rule allows. -/
def jd : (e : Cl) → Tm → Tm → Option (Con (gk e) .st)
  | e, t, .box => match er e t with
    | some (.knd σ K) => some (.all σ.er K.el)
    | _ => none
  | e, t, T@(.pi A' T') => match er e T with
    | some (.con .st C) => some C
    | some (.knd σ K) => match er e t with
      | some (.con τ D) => if h : τ = σ then some (K.inst (h ▸ D)) else none
      | _ => none
    | some (.con _ _) => none
    | none => match t with
      | .lam A t' => match er e A, er e A' with
        | some (.con .st CA), some (.con .st _) => (jd (none::e) t' T').map fun C => .fn false CA C
        | some (.knd σ KA), some (.knd σ' _) => if σ' = σ then (jd (some σ::e) t' T').map fun C => .all σ.er (.fn false KA C) else none
        | _, _ => none
      | _ => none
  | e, t, T => match er e T with
    | some (.con .st C) => some C
    | some (.knd σ K) => match er e t with
      | some (.con τ D) => if h : τ = σ then some (K.inst (h ▸ D)) else none
      | _ => none
    | _ => none

/-- Classes and J-types of the variables of a context. -/
def ctx : List Tm → Option ((e : Cl) × List (Con (gk e) .st))
  | [] => some ⟨[],[]⟩
  | A::Γ => match ctx Γ with
    | none => none
    | some ⟨e,E⟩ => match er e A with
      | some (.con .st C) => some ⟨none::e,C::E⟩
      | some (.knd σ K) => some ⟨some σ::e,K::E.map (Con.wk σ.er)⟩
      | _ => none
end FiniteTypes
