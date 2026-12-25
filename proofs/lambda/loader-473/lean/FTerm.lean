-- maxilism | CC BY 4.0
import Church
import FRule

/-! The 473-bit term in de Bruijn syntax, block by block. A call takes a table and then a counter. A row has five fields:
    its map, its level numeral, its birth label, its extender and its saved table. The level numeral is `G NIL o`, the
    value of the row's own call G on the empty table, where o is the argument of the driver. The extender
    EXT = λA. G (λc y. A c (w c y)) runs the row's call on its saved table w followed by a partial table A.
    PAIR = λg d i. (λa u t. a) GUARD drops the fields of the saved row that it does not use.
    The gate GUARD = g i (f i RET) (i (i (λQ. n) i)) adds the tag of the saved row and the image of its birth label i.
    The numeral i (i (λQ. n) i) is C^(3i-1) K_n for i ≥ 1, where n is the counter of the call and K_n = λQ. n. For a
    sum S < 3i the gate runs RET = λP. k COPY with P = C^(3i-1-S) K_n. Otherwise it returns n acc, which is acc^n.
    The lookup starts at x KI P x. For P = C^(i-1) K_n this is x if x < i and n·x otherwise. For each saved row the
    scan compares two towers and selects with SEL5 = λA B C D E. B. The driver runs 16 times from 2.
    The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Code
open BBZ.Head (E)
open BBZ.Head.E

def two' (x : E) := E.lam (E.lam x)
def three (x : E) := E.lam (two' x)
def five (x : E) := E.lam (E.lam (three x))
def ident : E := .lam 0
/-- `C x = λW. W x`. The label n is `λz. C^n z`. -/
def tupl : E := .lam (.lam (0 ⬝ 1))
/-- λa b. b, used as KI in the scan and the start value, the empty table and the base call. -/
def kI : E := two' 0
/-- SEL5 = λA B C D E. B -/
def sel5 : E := five 3

/-! Inside SCAN (λp s j): 0 j, 1 s, 2 p, 3 x, 4 P, 5 i, 6 d, 7 g, 8 v, 9 k, 10 u, 11 b, 12 f.
    d is the saved row's level numeral, j the scanned row's birth label, s its level numeral,
    p its map, f the acting row's map and x the label looked up. -/
-- λp s j. d j j (f (p j) s (x j) KI) SEL5 I (p j)
def scanTerm : E :=
  three (6 ⬝ 0 ⬝ 0 ⬝ (12 ⬝ (2 ⬝ 0) ⬝ 1 ⬝ (3 ⬝ 0) ⬝ kI) ⬝ sel5 ⬝ ident ⬝ (2 ⬝ 0))
/-! Inside LOOK (λx): 0 x, 1 P, 2 i, 3 d, 4 g, 5 v, 6 k, 7 u, 8 b, 9 f, 10 n, 11 w. -/
-- x KI P x, where P is C^(i-1) K_n whenever the return runs
def startTerm : E := 0 ⬝ kI ⬝ 1 ⬝ 0
-- v SCAN START
def lookTerm : E := .lam (5 ⬝ scanTerm ⬝ startTerm)
-- inside λF (under λL c): c (λz. L (F z))
def wrapTerm : E := .lam (1 ⬝ .lam (3 ⬝ (1 ⬝ 0)))
/-! RET's environment (λP): 0 P, 1 i, 2 d, 3 g, 4 v, 5 k, 6 u, 7 b, 8 f, 9 n, 10 w, 11 G,
    12 o. -/
-- (λL c. w WRAP) LOOK: the current table with every map composed with LOOK
def copyTerm : E := two' (12 ⬝ wrapTerm) ⬝ lookTerm
-- λP. k COPY
def returnTerm : E := .lam (5 ⬝ copyTerm)
/-! PAIR's environment (λg d i): 0 i, 1 d, 2 g, 3 v, 4 k, 5 u, 6 b, 7 f, 8 n, 9 w, 10 G, 11 o. -/
-- λQ. n: the constant K_n, n at index 9 under λQ
def knTerm : E := .lam 9
-- g i (f i RET) (i (i (λQ. n) i)), the gate
def guardTerm : E := 2 ⬝ 0 ⬝ (7 ⬝ 0 ⬝ returnTerm) ⬝ (0 ⬝ (0 ⬝ knTerm ⬝ 0))
-- λg d i. (λa u t. a) GUARD
def pairTerm : E := three (three 2 ⬝ guardTerm)
-- λf b u k v. v PAIR
def rowTerm : E := five (0 ⬝ pairTerm)
/-! CALL's environment (λG w n): 0 n, 1 w, 2 G, 3 o. -/
-- w ROW (n n)
def loopTerm : E := 1 ⬝ rowTerm ⬝ (0 ⬝ 0)
-- inside λc y (under λA): A c (w c y)
def appTerm : E := two' (2 ⬝ 1 ⬝ (4 ⬝ 1 ⬝ 0))
-- λA. G (λc y. A c (w c y))
def extTerm : E := .lam (3 ⬝ appTerm)
def emptyTerm : E := kI
/-! Inside NEW (λc, under λK): 0 c, 1 K, 2 n, 3 w, 4 G, 5 o. -/
-- the level numeral G NIL o
def levelTerm : E := 4 ⬝ emptyTerm ⬝ 5
-- λc. c I (G NIL o) (n C) K w: the new row as a one-row table
def newTerm : E := .lam (0 ⬝ ident ⬝ levelTerm ⬝ (2 ⬝ tupl) ⬝ 1 ⬝ 3)
-- λG w n. (λK. K NEW) EXT (w ROW (n n)), with the variable o of the driver free
def callTerm : E := three (.lam (0 ⬝ newTerm) ⬝ extTerm ⬝ loopTerm)
-- λw n. n
def baseTerm : E := kI
def two : E := .lam (.lam (1 ⬝ (1 ⬝ 0)))
-- λo. o CALL BASE NIL o
def driver : E := .lam (0 ⬝ callTerm ⬝ baseTerm ⬝ emptyTerm ⬝ 0)
def runTerm : E := 0 ⬝ 0 ⬝ 0 ⬝ driver ⬝ 0
-- (λR. R R R V R) two
def program : E := .lam runTerm ⬝ two

def blc : E → String
  | .var j => String.ofList (List.replicate (j+1) '1') ++ "0"
  | .ap p q => "01" ++ blc p ++ blc q
  | .lam p => "00" ++ blc p
end BBZ.Code
