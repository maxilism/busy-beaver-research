-- maxilism | CC BY 4.0
import Contest
/-! The 397-bit term and the syntax tree of Ralph Loader's contest entry.
    `Many` denotes zero or more textbook beta steps. The flag o fixes
    the order for operands and call arguments in CSource.lean.
    Free Return, the calculus and the extraction method are hzyhhzy's. -/
set_option autoImplicit false
namespace BLC
open BBZ.Head BBZ.Beta BBZ.DOne.T397
open Audit (encode decode Many redexFree)

theorem loader397 : ∃ t : E, encode t = Audit.bits bits ∧ bits.length = 397 ∧
    decode 397 (Audit.bits bits) = some (t, []) ∧ size t = 397 ∧ closedAt 0 t = true ∧
    ∃ n d : Nat, (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = n) ∧ n < d ∧
      (∀ u, (Many t u ∧ redexFree u = true) ↔ u = church d) ∧ (encode (church d)).length = 5*d+6 := by
  obtain ⟨enc,len,dec,sz,cl,_,gt,nf,b⟩ := result397
  exact ⟨program,enc,len,dec,sz,cl,Loader.number,_,CSource.C_number,gt,nf,b⟩

end BLC
#print axioms BLC.loader397
