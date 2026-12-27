-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Progress397
/- At radix two the first shifted label is exactly twice its pure label. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver

theorem radix_two : RunG 2 2 [] 2 256 := by
  let t : Row := .mk 1 [] id
  have l : Laws 2 2 t := by
    refine ⟨by decide, ?_, ?_⟩
    · intro j a b
      change 0 < j at a
      have e : j = 1 := by omega
      subst j
      rw [rename,sh_src,show t.src = [] from rfl,shade_nil,List.foldl_nil]
      rfl
    · intro s e; cases e
  have child : RunG 2 1 (ret 2 2 [t] t) 2 16 := by
    let s := t.shift (rename 2 2 (sh 2 t) (birth 2 (lev 2 t.k)))
    have e : 2*birth 2 (lev 2 s.k) ≤ s.f (birth 2 (lev 2 s.k)) := by
      change 4 ≤ rename 2 2 (sh 2 t) 2 2
      rw [rename,sh_src,show t.src = [] from rfl,shade_nil,List.foldl_nil]
      decide
    change RunG 2 1 [s] 2 ((2^2)^2)
    exact .next (.reject e .done) .zero
  exact .next .done (.next (.invoke rfl l (by decide : 2^2 ≤ 16) child .done) .zero)

#print axioms radix_two
end BBZ.DOne.Rev
