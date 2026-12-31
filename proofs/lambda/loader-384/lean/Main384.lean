-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import Contest
set_option autoImplicit false
namespace BLC
open BBZ.Head BBZ.Beta BBZ.DOne.ColdReader
open Audit (encode decode Many redexFree)

/-- Loader's contest entry with unbounded integers, for both uniform evaluation orders. -/
theorem loader384 :
    encode program = Audit.bits bits ∧ bits.length = 384 ∧
    decode 384 (Audit.bits bits) = some (program, []) ∧
    (encode program).length = 384 ∧ closedAt 0 program = true ∧
    ∃ n d : Nat, (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = n) ∧ n < d ∧
      Many program (church d) ∧ redexFree (church d) = true ∧
      (∀ u, (Many program u ∧ redexFree u = true) ↔ u = church d) ∧
      (encode (church d)).length = 5*d+6 ∧ 5*n+6 < (encode (church d)).length := by
  obtain ⟨⟨enc,len,dec,sz,cl⟩,_,d,gt,nf,b⟩ := BBZ.DOne.Port384.Auxiliary.result384
  obtain ⟨red,norm⟩ := (nf (church d)).mpr rfl
  exact ⟨enc,len,dec,sz,cl,Loader.number,d,CSource.C_number,gt,red,norm,nf,b,by omega⟩
end BLC
#print axioms BLC.loader384
