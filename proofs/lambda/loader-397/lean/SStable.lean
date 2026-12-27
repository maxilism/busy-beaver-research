-- maxilism | CC BY 4.0 for original contributions
import SBind
import SMatch
import SCoin

/- Pointwise equivalence lifts through the definitions of eligibility,
   winning, and choice. These are structural congruences: no collection,
   existence of minima, or antisymmetry arguments are needed here. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {i t : Lev} {g h : Ctx} {Γ : Hyps h} {M P K d : Nat}
variable {S T : View t h} {F : Prog t (i::g)}

private structure Paired (Γ : Hyps h) (S T : View t h) : Prop where
  left : lin S.base ∈ Γ
  right : lin T.base ∈ Γ
  agree : works S T ∈ Γ

private theorem Paired.up (p : Paired Γ S T) (k : Lev) :
    Paired (more k Γ) (S.ren (wk k)) (T.ren (wk k)) := by
  have a := more_mem k p.left
  have b := more_mem k p.right
  have e := more_mem k p.agree
  rw [Form.up,linRen] at a b
  rw [Form.up,worksRen] at e
  exact ⟨a,b,e⟩

private theorem impCongr {a a' b b' : Form h} (p : RPrv M P d Γ (a.iffF a'))
    (q : RPrv M P d Γ (b.iffF b')) : RPrv M P (d+26) Γ ((a.imp b).iffF (a'.imp b')) :=
  negCoin (andCoin (p.mono (by omega)) (negCoin q))

private theorem allCongr {a b : Form (i::h)} (p : RPrv M P d (more i Γ) (a.iffF b)) :
    RPrv M P (d+25) Γ ((Form.all i a).iffF (.all i b)) :=
  negCoin (exCoin (negCoin p))

/-- Matching linear views choose the same outputs. The same candidate
    and competitor witnesses may be used on both sides. -/
theorem bindStable (p : Sound F K M P d) (w : amount F+1000 ≤ M) (ρ : Ren g h) (z : V h (cell t))
    (a : lin S.base ∈ Γ) (b : lin T.base ∈ Γ) (e : works S T ∈ Γ) :
    RPrv M P (d+1000) Γ (((bind F).run S ρ z).iffF ((bind F).run T ρ z)) := by
  have u : 7*typeSlot t+1000 ≤ M := by unfold amount at w; omega
  have c : Paired Γ S T := ⟨a,b,e⟩
  have arg := c.up i
  have alt := arg.up i
  have out := alt.up (cell t)
  refine RPrv.mono (d:=d+300) ?_ (by omega)
  refine exCoin (andCoin ?_ (andCoin ?_ (allCongr (impCongr (andCoin ?_ (exCoin ?_)) ?_))))
  · exact (permitMatch .z u arg.agree).mono (by omega)
  · exact (p.stable _ _ arg.left arg.right arg.agree).mono (by omega)
  · exact (permitMatch .z u alt.agree).mono (by omega)
  · exact (p.stable _ _ out.left out.right out.agree).mono (by omega)
  · exact (cmpMatch (.s .z) .z u alt.agree).mono (by omega)

#print axioms bindStable
end FiniteTypes.Birth
