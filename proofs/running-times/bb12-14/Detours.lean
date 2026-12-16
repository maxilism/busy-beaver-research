-- maxilism • CC BY 4.0. A zipper with eventually-blank tails.
import Std
namespace Detours
abbrev Tape := List Bool × Bool × List Bool
abbrev C := Char × Tape

def move (d : Char) (w : Bool) (t : Tape) : Tape :=
  if d == 'R' then (w :: t.1, t.2.2.headD false, t.2.2.drop 1)
  else (t.1.drop 1, t.1.headD false, w :: t.2.2)

def ins (tm : String) (q : Char) (b : Bool) : Char × Char × Bool :=
  let row := ((tm.splitOn "_")[q.toNat - 'A'.toNat]!).toList
  let i := if b then 3 else 0
  (row[i+2]!, row[i+1]!, row[i]! == '1')
def step (tm : String) (c : C) : C :=
  let a := ins tm c.1 c.2.2.1
  (a.1, move a.2.1 a.2.2 c.2)

def run (tm : String) : Nat → C → C
  | 0,c => c
  | n+1,c => run tm n (step tm c)

def p := "1RB1RA_1RI1RC_0LD1LG_0RE1LD_1RZ1RF_0LL0RA_1RA0LH_1LG1LH_1RK0LJ_1LH1LI_0LL0RD_0LH1LK"
def m := p.replace "_1LH1LI_" "_1RL1LI_"
def r := "1RB1RA_1RI1RC_0LD1LG_0RE1LD_1LL1RF_1RM0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LG1LN_1RN0LH_1RK0LL"
def v := (r.replace "1RZ0LL" "1RZ1LM").replace "_1RK0LL" "_0RK0LL"
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem slots : ins p 'J' false = ('H','L',true) ∧ ins m 'J' false = ('L','R',true) ∧ ins m 'L' false = ('H','L',false) ∧ ins m 'H' true = ('H','L',true) ∧ ins r 'N' false = ('K','R',true) ∧ ins v 'N' false = ('K','R',false) ∧ ins r 'K' true = ('L','L',false) ∧ ins v 'K' true = ('M','L',true) ∧ ins v 'M' false = ('N','R',true) ∧ ins v 'N' true = ('L','L',false) ∧ ins r 'K' false = ('Z','R',true) ∧ ins v 'K' false = ('Z','R',true) := by native_decide
macro "local_sim" : tactic => `(tactic| (obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12⟩ := slots; simp [run, step, move, *]))
theorem splice12 (l u : List Bool) :
    let c : C := ('J',l,false,false::u)
    run p 1 c = run m 3 c := by local_sim

theorem splice14 (l u : List Bool) :
    let c : C := ('N',l,false,true::u)
    run r 2 c = run v 4 c := by local_sim

theorem terminal14 (l u : List Bool) :
    let c : C := ('N',l,false,false::u)
    run r 2 c = ('Z', true::true::l,u.headD false,u.drop 1) ∧
    run v 2 c = ('Z', true::false::l,u.headD false,u.drop 1) := by local_sim

def blank (q : Char) : C := (q,[],false,[])
-- Strip only the invisible outer padding, not zeros between ones.
def trim (l : List Bool) := (l.reverse.dropWhile (!·)).reverse
def norm (c : C) : C := (c.1,trim c.2.1,c.2.2.1,trim c.2.2.2)
example : norm (run p 12 (blank 'A')) = norm (run m 19 (blank 'G')) := by native_decide
example : norm (run v 1 (blank 'L')) = blank 'G' := by native_decide
-- The two arithmetic junctions in the optional visit-count bound (NOTE.md).
example (D y : Nat) (h : 4*y+8 ≤ D) (odd : D%2=1) :
    2*y+2 ≤ (D-3)/2-1 := by omega
example (p H w : Nat) (hp : 8*H+4 ≤ p) (hw : p ≤ w) :
    H < (w+1)/2 := by omega
end Detours
