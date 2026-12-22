-- maxilism | CC BY 4.0
import Loader
/-! A small semantics for the C subset used by loader.c, on the syntax tree of the contest text. Signed unbounded ints,
    two's complement bit operations, floor division (contest rule 7), real globals r and a, uninitialised locals = none,
    order of evaluation of operands and arguments given by the flag o. Loader's program is by Ralph Loader.
    contest.py compares the syntax tree below with the published text. -/
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
namespace CSource
inductive Nm | r | a | x | y | v | c | t | f | d | u deriving DecidableEq
inductive Fn | P | Z | L | S | A | D deriving DecidableEq
inductive UO | bnot | neg
inductive BO | bor | band | lt | gt | shl | shr | add | sub | mul | div | mod
inductive Ex
  | num (n : Nat) | var (x : Nm) | set (x : Nm) (e : Ex) | setdiv (x : Nm) (e : Ex) | comma (a b : Ex) | cond (c a b : Ex)
  | or (a b : Ex) | and (a b : Ex) | bin (o : BO) (a b : Ex) | un (o : UO) (a : Ex)
  | call1 (f : Fn) (a : Ex) | call2 (f : Fn) (a b : Ex) | call4 (f : Fn) (a b c d : Ex)
structure Gl where
  r : Int
  a : Int
structure Lo where
  x : Option Int := none
  y : Option Int := none
  v : Option Int := none
  c : Option Int := none
  t : Option Int := none
  f : Option Int := none
  d : Option Int := none
  u : Option Int := none
structure Mem where
  g : Gl
  l : Lo
def get : Nm → Mem → Option Int
  | .r, m => some m.g.r | .a, m => some m.g.a | .x, m => m.l.x | .y, m => m.l.y | .v, m => m.l.v
  | .c, m => m.l.c | .t, m => m.l.t | .f, m => m.l.f | .d, m => m.l.d | .u, m => m.l.u
def put : Nm → Int → Mem → Mem
  | .r, w, ⟨g,l⟩ => ⟨{g with r := w},l⟩ | .a, w, ⟨g,l⟩ => ⟨{g with a := w},l⟩ | .x, w, ⟨g,l⟩ => ⟨g,{l with x := some w}⟩
  | .y, w, ⟨g,l⟩ => ⟨g,{l with y := some w}⟩ | .v, w, ⟨g,l⟩ => ⟨g,{l with v := some w}⟩ | .c, w, ⟨g,l⟩ => ⟨g,{l with c := some w}⟩
  | .t, w, ⟨g,l⟩ => ⟨g,{l with t := some w}⟩ | .f, w, ⟨g,l⟩ => ⟨g,{l with f := some w}⟩ | .d, w, ⟨g,l⟩ => ⟨g,{l with d := some w}⟩
  | .u, w, ⟨g,l⟩ => ⟨g,{l with u := some w}⟩
/-- Two's complement & and |. -/
def band : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n) | .negSucc m, .ofNat n => .ofNat (n ^^^ (n &&& m))
  | .ofNat m, .negSucc n => .ofNat (m ^^^ (m &&& n)) | .negSucc m, .negSucc n => .negSucc (m ||| n)
def bor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n) | .negSucc m, .ofNat n => .negSucc (m ^^^ (m &&& n))
  | .ofNat m, .negSucc n => .negSucc (n ^^^ (n &&& m)) | .negSucc m, .negSucc n => .negSucc (m &&& n)
def uop : UO → Int → Int
  | .bnot, z => -z-1 | .neg, z => -z
/-- Rule 7 of the contest. `Int./` is floor division for a positive divisor; a divisor ≤ 0 is undefined. -/
def bop : BO → Int → Int → Option Int
  | .bor, p, q => some (bor p q) | .band, p, q => some (band p q)
  | .lt, p, q => some (if p < q then 1 else 0) | .gt, p, q => some (if p > q then 1 else 0)
  | .shl, p, q => some (if 0 ≤ q then p * 2^q.toNat else p / 2^(-q).toNat)
  | .shr, p, q => some (if 0 ≤ q then p / 2^q.toNat else p * 2^(-q).toNat)
  | .add, p, q => some (p+q) | .sub, p, q => some (p-q) | .mul, p, q => some (p*q)
  | .div, p, q => if 0 < q then some (p/q) else none | .mod, p, q => if 0 < q then some (p - p/q*q) else none
abbrev M := Mem → Option (Int × Mem)
abbrev Call := Fn → List Int → Gl → Option (Int × Gl)
/-- Evaluate a and b, a first if o, b first if not. -/
def both (o : Bool) (a b : M) (k : Int → Int → M) : M := fun m => match o with
  | true => (a m).bind fun p => (b p.2).bind fun q => k p.1 q.1 q.2
  | false => (b m).bind fun q => (a q.2).bind fun p => k p.1 q.1 p.2
def docall (call : Call) (f : Fn) (xs : List Int) : M := fun m => (call f xs m.g).map fun p => (p.1,⟨p.2,m.l⟩)
def ev (call : Call) (o : Bool) : Ex → M
  | .num n => fun m => some (n,m)
  | .var x => fun m => (get x m).map fun w => (w,m)
  | .set x e => fun m => (ev call o e m).map fun p => (p.1,put x p.1 p.2)
  | .setdiv x e => fun m => (ev call o e m).bind fun p => (get x p.2).bind fun w => (bop .div w p.1).map fun w => (w,put x w p.2)
  | .comma a b => fun m => (ev call o a m).bind fun p => ev call o b p.2
  | .cond c a b => fun m => (ev call o c m).bind fun p => if p.1 ≠ 0 then ev call o a p.2 else ev call o b p.2
  | .or a b => fun m => (ev call o a m).bind fun p => if p.1 ≠ 0 then some (1,p.2) else
      (ev call o b p.2).map fun q => (if q.1 ≠ 0 then 1 else 0,q.2)
  | .and a b => fun m => (ev call o a m).bind fun p => if p.1 ≠ 0 then
      (ev call o b p.2).map fun q => (if q.1 ≠ 0 then 1 else 0,q.2) else some (0,p.2)
  | .bin b p q => both o (ev call o p) (ev call o q) fun w z m => (bop b w z).map fun w => (w,m)
  | .un b p => fun m => (ev call o p m).map fun p => (uop b p.1,p.2)
  | .call1 f p => fun m => (ev call o p m).bind fun p => docall call f [p.1] p.2
  | .call2 f p q => both o (ev call o p) (ev call o q) fun w z => docall call f [w,z]
  | .call4 f p q s t => fun m => match o with
    | true => (ev call o p m).bind fun p => (ev call o q p.2).bind fun q => (ev call o s q.2).bind fun s => (ev call o t s.2).bind fun t =>
        docall call f [p.1,q.1,s.1,t.1] t.2
    | false => (ev call o t m).bind fun t => (ev call o s t.2).bind fun s => (ev call o q s.2).bind fun q => (ev call o p q.2).bind fun p =>
        docall call f [p.1,q.1,s.1,t.1] p.2
def whileF (cond body : M) : Nat → Mem → Option Mem
  | 0, _ => none
  | n+1, m => (cond m).bind fun p => if p.1 ≠ 0 then (body p.2).bind fun q => whileF cond body n q.2 else some p.2
def paramsP : List Nm := [.y, .x]
def initsP : List (Nm × Ex) := []
def uninitP : List Nm := []
def retP : Ex := (.bin .shl (.bin .sub (.var .y) (.un .bnot (.var .y))) (.var .x))
def paramsZ : List Nm := [.x]
def initsZ : List (Nm × Ex) := []
def uninitZ : List Nm := []
def retZ : Ex := (.set .r (.cond (.bin .mod (.var .x) (.num 2)) (.num 0) (.bin .add (.num 1) (.call1 .Z (.bin .div (.var .x) (.num 2))))))
def paramsL : List Nm := [.x]
def initsL : List (Nm × Ex) := []
def uninitL : List Nm := []
def retL : Ex := (.bin .shr (.bin .div (.var .x) (.num 2)) (.call1 .Z (.var .x)))
def paramsS : List Nm := [.v, .y, .c, .t]
def initsS : List (Nm × Ex) := [(.f, (.call1 .L (.var .t))), (.x, (.var .r))]
def uninitS : List Nm := []
def retS : Ex := (.cond (.bin .sub (.var .f) (.num 2)) (.cond (.bin .gt (.var .f) (.num 2)) (.cond (.bin .sub (.var .f) (.var .v)) (.bin .sub (.var .t) (.bin .mul (.bin .gt (.var .f) (.var .v)) (.var .c))) (.var .y)) (.call2 .P (.var .f) (.call2 .P (.call4 .S (.var .v) (.var .y) (.var .c) (.call1 .L (.var .x))) (.call4 .S (.bin .add (.var .v) (.num 2)) (.set .t (.call4 .S (.num 4) (.num 13) (.un .neg (.num 4)) (.var .y))) (.var .c) (.call1 .Z (.var .x)))))) (.call2 .A (.call4 .S (.var .v) (.var .y) (.var .c) (.call1 .L (.var .x))) (.call4 .S (.var .v) (.var .y) (.var .c) (.call1 .Z (.var .x)))))
def paramsA : List Nm := [.y, .x]
def initsA : List (Nm × Ex) := []
def uninitA : List Nm := []
def retA : Ex := (.cond (.bin .sub (.call1 .L (.var .y)) (.num 1)) (.bin .shl (.num 5) (.call2 .P (.var .y) (.var .x))) (.call4 .S (.num 4) (.var .x) (.num 4) (.call1 .Z (.var .r))))
def paramsD : List Nm := [.x]
def initsD : List (Nm × Ex) := [(.c, (.num 0)), (.t, (.num 7)), (.u, (.num 14))]
def uninitD : List Nm := [.f, .d]
def condD : Ex := (.comma (.and (.var .x) (.call1 .D (.bin .sub (.var .x) (.num 1)))) (.and (.bin .mod (.setdiv .x (.num 2)) (.num 2)) (.num 1)))
def bodyD : Ex := (.comma (.comma (.comma (.comma (.comma (.set .d (.call1 .L (.call1 .L (.call1 .D (.var .x))))) (.set .f (.call1 .L (.var .r)))) (.set .x (.call1 .L (.var .r)))) (.or (.bin .sub (.var .c) (.var .r)) (.comma (.or (.or (.call1 .L (.var .u)) (.bin .sub (.call1 .L (.var .r)) (.var .f))) (.and (.bin .mod (.setdiv .x (.num 2)) (.num 2)) (.comma (.set .u (.call4 .S (.num 4) (.var .d) (.num 4) (.var .r))) (.set .t (.call2 .A (.var .t) (.var .d)))))) (.and (.bin .band (.bin .div (.var .f) (.num 2)) (.bin .mod (.setdiv .x (.num 2)) (.num 2))) (.comma (.comma (.set .c (.call2 .P (.var .d) (.var .c))) (.set .t (.call4 .S (.num 4) (.num 13) (.un .neg (.num 4)) (.var .t)))) (.set .u (.call4 .S (.num 4) (.num 13) (.un .neg (.num 4)) (.var .u)))))))) (.and (.and (.var .c) (.bin .mod (.setdiv .x (.num 2)) (.num 2))) (.comma (.set .t (.call2 .P (.and (.bin .bor (.bin .band (.un .bnot (.var .u)) (.num 2)) (.bin .mod (.setdiv .x (.num 2)) (.num 2))) (.set .u (.bin .shl (.num 1) (.call2 .P (.call1 .L (.var .c)) (.var .u))))) (.call2 .P (.call1 .L (.var .c)) (.var .t)))) (.set .c (.var .r))))) (.and (.bin .band (.bin .div (.var .u) (.num 2)) (.bin .mod (.setdiv .x (.num 2)) (.num 2))) (.comma (.comma (.set .c (.call2 .P (.var .t) (.var .c))) (.set .u (.call4 .S (.num 4) (.num 13) (.un .neg (.num 4)) (.var .t)))) (.set .t (.num 9)))))
def retD : Ex := (.set .a (.call2 .P (.call2 .P (.var .t) (.call2 .P (.var .u) (.call2 .P (.var .x) (.var .c)))) (.var .a)))
def mainBody : Ex := (.call1 .D (.call1 .D (.call1 .D (.call1 .D (.call1 .D (.num 99))))))
def setAll : List Nm → List Int → Mem → Option Mem
  | [], [], m => some m
  | n::ns, w::ws, m => setAll ns ws (put n w m)
  | _, _, _ => none
def setInits (call : Call) (o : Bool) : List (Nm × Ex) → Mem → Option Mem
  | [], m => some m
  | (n,e)::l, m => (ev call o e m).bind fun p => setInits call o l (put n p.1 p.2)
def params : Fn → List Nm | .P => paramsP | .Z => paramsZ | .L => paramsL | .S => paramsS | .A => paramsA | .D => paramsD
def inits : Fn → List (Nm × Ex) | .P => initsP | .Z => initsZ | .L => initsL | .S => initsS | .A => initsA | .D => initsD
def ret : Fn → Ex | .P => retP | .Z => retZ | .L => retL | .S => retS | .A => retA | .D => retD
/-- A call: parameters, initialised locals (others undefined), the while loop of D, the return expression. Fuel bounds
    the depth of calls and the number of rounds of the loop. -/
def fn (o : Bool) : Nat → Call
  | 0, _, _, _ => none
  | k+1, f, args, g => (setAll (params f) args ⟨g,{}⟩).bind fun m => (setInits (fn o k) o (inits f) m).bind fun m =>
      (match f with | .D => whileF (ev (fn o k) o condD) (ev (fn o k) o bodyD) k m | _ => some m).bind fun m =>
        (ev (fn o k) o (ret f) m).map fun (p : Int × Mem) => (p.1,p.2.g)
/-- main, with the globals initialised to 0 as C requires. -/
def cmain (o : Bool) (k : Nat) : Option Int := (ev (fn o k) o mainBody ⟨⟨0,0⟩,{}⟩).map fun p => p.1
/-- The C program returns n. -/
def CReturns (o : Bool) (n : Int) : Prop := ∃ k, cmain o k = some n
end CSource
