-- maxilism | CC BY 4.0
import Bits
import Contest
/-! The whole claim in one statement, from the 511 bits to the contest text of Loader's program. `encode` is the published
    binary code, `Many` any number of textbook beta steps, `redexFree` says that there is no (λ.t) u anywhere
    (Textbook.lean and Bits.lean). `CSource.CReturns o m` says that the contest entry loader.c, read with unbounded ints,
    returns m. o is the order in which operands and arguments are evaluated (CSource.lean).
    The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BLC
open BBZ.Head BBZ.Head.E BBZ.Beta
theorem loader511 : ∃ t : E, encode t = bits text ∧ text.length = 511 ∧ closedAt 0 t = true ∧
    ∃ n d : Nat, (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = n) ∧ n < d ∧
      (∀ u, (Many t u ∧ redexFree u = true) ↔ u = church d) ∧ (encode (church d)).length = 5*d+6 := by
  obtain ⟨t,h1,h2,h3,n,d,r,l,u,s⟩ := claim
  have e : Loader.number = n := (r _).mp BBZ.Code.beats_loader.2.1
  exact ⟨t,h1,h2,h3,n,d,fun o m => e ▸ CSource.C_number o m,l,u,s⟩
end BLC
#print axioms BLC.loader511
