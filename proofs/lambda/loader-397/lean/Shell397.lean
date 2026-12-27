-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Select397
import NRun
/- The fixed 36-bit shell and the numeral adequacy theorem. -/
set_option autoImplicit false
namespace BBZ.DOne.T397
open BBZ.Head BBZ.Beta
open Rev (V chain_two)

theorem shell (step : ∀ j, Rev.RunG (chain V j) (chain V j) [] (chain V j) (chain V (j+1)))
    (init : Has [] two (Num 2))
    (drive : ∀ {o y} {e : Head.Env}, 2 ≤ o → Rev.RunG o o [] o y → Has e driver (Num o ⇾ Num y)) :
    Has [] program (Num (chain V 16)) := by
  apply lets
  have R := init.here []
  have N : Has [.close two []] (0 ⬝ 0 ⬝ 0) (Num 16) := Head.power (Head.power R R) R
  have P : Has [.close two []] driver (Step (fun j => Num (chain V j))) :=
    universal fun j => drive (chain_two j) (step j)
  exact ap (ap (numeral N (fun j => Num (chain V j))) P) R

theorem exact_normal (p : Has [] program (Num (chain V 16))) :
    (∀ u, (Audit.Many program u ∧ Audit.redexFree u = true) ↔ u = church (chain V 16)) ∧
    (Audit.encode (church (chain V 16))).length = 5*chain V 16+6 := by
  obtain ⟨red,nf,l,uniq⟩ := Beta.exact_of_num p (chain_two 16)
  refine ⟨fun u => ⟨fun e => uniq u ((Audit.many_iff _ _).mp e.1) ((Audit.normal_iff _).mpr e.2), ?_⟩,?_⟩
  · rintro rfl
    exact ⟨(Audit.many_iff _ _).mpr red,(Audit.normal_iff _).mp nf⟩
  rw [Audit.encode_length,l]

#print axioms shell
#print axioms exact_normal
end BBZ.DOne.T397
