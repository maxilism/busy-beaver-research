-- maxilism | CC BY 4.0
import Church
import FRule

/-! The 511-bit term in de Bruijn syntax, block by block. A row stores its map, the pair X of its call and its saved
    table, its level and its birth. The level is the numeral `g o nil`, the value of the row's own call function g on the
    empty table, where o is the argument of the driver and stays fixed during one run. This value rises with the level.
    For each saved row, the scan of a return runs one test on two towers: the image of the row's tag applied to the
    current level, and the label being renamed applied to the row's birth. It ends with λa b. b. The start value of the
    lookup uses the first argument P of the return, which is λa b. b whenever a return runs. The driver runs 27 times
    from 3, so every counter, label and level value is a power of 3 (FPow).
    The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Code
open BBZ.Head (E)
open BBZ.Head.E

def two' (x : E) := E.lam (E.lam x)
def three (x : E) := E.lam (two' x)
def ident : E := .lam 0
/-- `C x = λW. W x`. The label n is `λz. C^n z`. -/
def tupl : E := .lam (.lam (0 ⬝ 1))

def quad (x : E) := E.lam (three x)
-- p G s j
def hitTerm : E := three (6 ⬝ 3)
-- f (p j) l (x j) (λa. j j) (s j H) (λa b. b): the odd comparison. l is odd, the row's level s
-- is scaled by the birth j of the scanned row
def scanTerm : E := quad (14 ⬝ (3 ⬝ 0) ⬝ 8 ⬝ (4 ⬝ 0) ⬝ .lam (1 ⬝ 1) ⬝ (1 ⬝ 0 ⬝ hitTerm) ⬝ two' 0)
-- i (λQ. m) (x P) x, where P is λa b. b whenever the return runs
def startTerm : E := 3 ⬝ .lam 2 ⬝ (0 ⬝ 2) ⬝ 0
-- x
def lookTerm : E := .lam (7 ⬝ scanTerm ⬝ startTerm)
-- F, then z
def wrapTerm : E := .lam (2 ⬝ .lam (4 ⬝ (1 ⬝ 0)))
-- L c y
def copyTerm : E := three (13 ⬝ wrapTerm ⬝ (9 ⬝ 1 ⬝ 0)) ⬝ lookTerm
-- P m
def returnTerm : E := two' (7 ⬝ (0 ⬝ 0) ⬝ copyTerm)
-- g G l i
def pairTerm : E := quad (3 ⬝ 0 ⬝ (7 ⬝ 0 ⬝ returnTerm) ⬝ (0 ⬝ (0 ⬝ two' 0)))
-- f X, then k v
def rowTerm : E := two' (0 ⬝ two' (0 ⬝ pairTerm))
def emptyTerm : E := two' 0
-- w n g o
def loopTerm : E := 0 ⬝ rowTerm ⬝ (1 ⬝ 1)
-- h s a (inside c y): X = λh s a. h g w
def packTerm : E := three (2 ⬝ 7 ⬝ 5)
-- the level number g o nil (inside c y)
def levelTerm : E := 4 ⬝ 5 ⬝ emptyTerm
-- c y
def extendTerm : E := two' (1 ⬝ ident ⬝ packTerm ⬝ levelTerm ⬝ (3 ⬝ tupl) ⬝ (2 ⬝ 1 ⬝ 0))
-- g n w; the variable o of the driver is free in it
def callTerm : E := three (2 ⬝ loopTerm ⬝ extendTerm)
def baseTerm : E := two' 1
def church3 : E := .lam (.lam (1 ⬝ (1 ⬝ (1 ⬝ 0))))
-- environment o R
def driver : E := .lam (0 ⬝ callTerm ⬝ baseTerm ⬝ 0 ⬝ emptyTerm)
def runTerm : E := 0 ⬝ 0 ⬝ driver ⬝ 0
def program : E := .lam runTerm ⬝ church3

def blc : E → String
  | .var j => String.ofList (List.replicate (j+1) '1') ++ "0"
  | .ap p q => "01" ++ blc p ++ blc q
  | .lam p => "00" ++ blc p
end BBZ.Code
