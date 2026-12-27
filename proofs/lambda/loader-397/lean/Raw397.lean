-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Bits
import LabelsBLC
/- The term in loader-397.lam, in de Bruijn syntax, and its exact bit list. -/
set_option autoImplicit false
namespace BBZ.DOne.T397
open BBZ.Head
open BBZ.Code (two' three tupl emptyTerm)
def grow := two' (0 ⬝ Head.ident ⬝ 2 ⬝ 6)
def probe := three (0 ⬝ three 0 ⬝ (8 ⬝ (2 ⬝ 0) ⬝ 6 ⬝ (3 ⬝ 0)) ⬝ two' (4 ⬝ 2))
def look := E.lam (1 ⬝ probe ⬝ (0 ⬝ two' 0 ⬝ 2 ⬝ 0))
def wrap := E.lam (1 ⬝ E.lam (3 ⬝ (1 ⬝ 0)))
def copy := two' (8 ⬝ wrap) ⬝ look
def back := E.lam (2 ⬝ E.lam copy)
def pair := E.lam (0 ⬝ (0 ⬝ E.lam 4) ⬝ (2 ⬝ 0 ⬝ back))
def row := two' pair
def sweep := 1 ⬝ row ⬝ 0
def extender := E.lam (3 ⬝ two' (2 ⬝ 4 ⬝ 1 ⬝ (4 ⬝ 1 ⬝ 0)))
def call := three (2 ⬝ (3 ⬝ 1) ⬝ two' (E.lam (0 ⬝ grow) ⬝ extender ⬝ sweep))
def base := E.lam 1
def driver := E.lam (0 ⬝ call ⬝ emptyTerm ⬝ tupl ⬝ base ⬝ emptyTerm ⬝ 0)
def two := two' (1 ⬝ (1 ⬝ 0))
def program := E.lam (0 ⬝ 0 ⬝ 0 ⬝ driver ⬝ 0) ⬝ two

def bits : List Nat := [
  0,1,0,0,0,1,0,1,0,1,0,1,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,1,0,1,1,1,1,0,
  0,1,1,1,1,1,0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,1,1,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,1,
  1,1,1,0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,1,0,1,0,1,1,1,1,0,1,1,1,1,1,0,1,1,0,0,1,0,1,1,1,1,1,1,0,1,1,
  0,1,0,0,1,0,1,1,1,0,0,0,0,0,0,0,0,1,0,1,1,0,0,1,1,0,0,0,1,1,1,1,1,0,0,1,0,1,1,1,1,0,1,0,0,0,0,1,
  1,1,1,0,0,0,0,1,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,0,0,0,0,1,1,1,1,1,0,0,1,1,1,0,1,0,0,
  0,0,1,0,1,1,1,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,0,0,0,1,0,0,1,0,1,0,1,1,1,1,1,1,1,1,1,1,0,0,1,
  1,1,1,0,1,0,1,1,1,1,1,1,1,0,0,1,1,1,1,1,0,1,0,0,0,0,0,0,1,1,1,1,1,1,0,1,1,1,0,0,1,0,1,0,1,1,0,0,
  0,0,0,1,0,1,1,1,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,1,1,0,0,0,1,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,
  0,0,1,1,1,0,0,1,1,1,0,1,0]
set_option maxRecDepth 20000 in
theorem source : Audit.encode program = Audit.bits bits ∧ bits.length = 397 ∧
    Beta.closedAt 0 program = true := by decide +kernel
#print axioms source
end BBZ.DOne.T397
