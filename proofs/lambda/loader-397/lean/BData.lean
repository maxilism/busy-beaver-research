-- maxilism | CC BY 4.0 for original contributions
import HighPair
import HighData

/- Deterministic union. Points are output labels. A book is a graph
   of a strict order together with its field on the diagonal. No set
   for the order before a given point is assumed to exist. Calculus:
   hzyhhzy, Free Return. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Ordered.High
variable {g h : Ctx} {k : Lev}

abbrev book (k : Lev) := pwr (cell k)
abbrev Rule (k : Lev) := Form [k,book k]

def cost (R : Rule k) := max (typeSlot k) (sz R)

def see (B : V g (book k)) (x y : V g k) :=
  Form.ex (cell k) ((Pair .z (.s x) (.s y)).conj (.mem (.s B) .z))

def pt (B : V g (book k)) (x : V g k) := see B x x

def lt (B : V g (book k)) (x y : V g k) := (see B x y).conj (Eqv x y).neg

def tick (R : Rule k) (B : V g (book k)) (x : V g k) := R.ren (put (put nilR B) x)

def ends (B : V g (book k)) := Form.all k (.all k ((lt (.s (.s B)) (.s .z) .z).imp
  ((pt (.s (.s B)) (.s .z)).conj (pt (.s (.s B)) .z))))

def chain (B : V g (book k)) := Form.all k (.all k (.all k
  ((lt (.s (.s (.s B))) (.s (.s .z)) (.s .z)).imp
    ((lt (.s (.s (.s B))) (.s .z) .z).imp (lt (.s (.s (.s B))) (.s (.s .z)) .z)))))

def tri (B : V g (book k)) (x y : V g k) := (lt B x y).or ((Eqv x y).or (lt B y x))

def total (B : V g (book k)) := Form.all k (.all k ((pt (.s (.s B)) (.s .z)).imp
  ((pt (.s (.s B)) .z).imp (tri (.s (.s B)) (.s .z) .z))))

def lin (B : V g (book k)) := (ends B).conj ((chain B).conj (total B))

def obey (R : Rule k) (B : V g (book k)) := Form.all k ((pt (.s B) .z).imp (tick R (.s B) .z))

def cols (B U : V g (book k)) (x y : V g k) :=
  Form.all k ((lt (.s B) .z (.s x)).iffF (lt (.s U) .z (.s y)))

def agree (B U : V g (book k)) (x : V g k) := (pt U x).conj (cols B U x x)

def past (B U : V g (book k)) (x : V g k) :=
  Form.all k ((lt (.s B) .z (.s x)).imp (agree (.s B) (.s U) .z))

def samePast (B U : V g (book k)) (x y : V g k) := (cols B U x y).conj (past B U x)

def initial (B U : V g (book k)) :=
  Form.all k ((pt (.s B) .z).imp (agree (.s B) (.s U) .z))

def bad (B U : V g (book k)) (x : V g k) := (pt B x).conj (agree B U x).neg

def early (B U : V g (book k)) (x : V g k) := (bad B U x).conj (past B U x)

def compareTest (B : V g (book k)) := Form.all (book k)
  ((Form.ex k (bad (.s (.s B)) (.s .z) .z)).imp (.ex k (early (.s (.s B)) (.s .z) .z)))

def hit (B : V g (book k)) (S : V g (pwr k)) (x : V g k) := (pt B x).conj (.mem S x)

def first (B : V g (book k)) (S : V g (pwr k)) (x : V g k) :=
  (hit B S x).conj (.all k ((lt (.s B) .z (.s x)).imp (Form.mem (.s S) .z).neg))

def minTest (B : V g (book k)) := Form.all (pwr k)
  ((Form.ex k (hit (.s (.s B)) (.s .z) .z)).imp (.ex k (first (.s (.s B)) (.s .z) .z)))

def valid (R : Rule k) (B : V g (book k)) :=
  (lin B).conj ((obey R B).conj ((compareTest B).conj (minTest B)))

def member (R : Rule k) (x : V g k) := Form.ex (book k) ((valid R .z).conj (pt .z (.s x)))

def edge (R : Rule k) (x y : V g k) := Form.ex (book k) ((valid R .z).conj (lt .z (.s x) (.s y)))

def joined (R : Rule k) (U : V g (book k)) :=
  (Form.all k ((pt (.s U) .z).iffF (member R .z))).conj
    (.all k (.all k ((lt (.s (.s U)) (.s .z) .z).iffF (edge R (.s .z) .z))))

def extra (R : Rule k) (c x : V g k) := (member R x).or (Eqv x c)

def extraLt (R : Rule k) (c x y : V g k) := (edge R x y).or ((member R x).conj (Eqv y c))

def added (R : Rule k) (c : V g k) (U : V g (book k)) :=
  (Form.all k ((pt (.s U) .z).iffF (extra R (.s c) .z))).conj
    (.all k (.all k ((lt (.s (.s U)) (.s .z) .z).iffF (extraLt R (.s (.s c)) (.s .z) .z))))

def topPt (B : V g (book k)) (c x : V g k) := (pt B x).or (Eqv x c)

def topLt (B : V g (book k)) (c x y : V g k) := (lt B x y).or ((pt B x).conj (Eqv y c))

def extend (B U : V g (book k)) (c : V g k) :=
  (Form.all k ((pt (.s U) .z).iffF (topPt (.s B) (.s c) .z))).conj
    (.all k (.all k ((lt (.s (.s U)) (.s .z) .z).iffF (topLt (.s (.s B)) (.s (.s c)) (.s .z) .z))))

def fullPast (B U : V g (book k)) (c : V g k) :=
  (Form.all k ((pt (.s B) .z).iffF (lt (.s U) .z (.s c)))).conj (initial B U)

/-- Restricted proofs supplied by the local rule implementation. `R`
    reads the order before a point, `N` reads the entire old order. -/
structure Laws (R N : Rule k) (M P d : Nat) : Prop where
  unique : ∀ {g : Ctx} {Γ : Hyps g} {B U : V g (book k)} {x y : V g k},
    lin B ∈ Γ → lin U ∈ Γ → samePast B U x y ∈ Γ → tick R B x ∈ Γ → tick R U y ∈ Γ →
    RPrv M P d Γ (Eqv x y)
  move : ∀ {g : Ctx} {Γ : Hyps g} {B U : V g (book k)} {x : V g k},
    lin B ∈ Γ → lin U ∈ Γ → samePast B U x x ∈ Γ → tick R B x ∈ Γ → RPrv M P d Γ (tick R U x)
  last : ∀ {g : Ctx} {Γ : Hyps g} {B U : V g (book k)} {c : V g k},
    lin B ∈ Γ → lin U ∈ Γ → fullPast B U c ∈ Γ → tick N B c ∈ Γ → RPrv M P d Γ (tick R U c)

end FiniteTypes.Birth
