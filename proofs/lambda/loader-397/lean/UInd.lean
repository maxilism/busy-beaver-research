-- maxilism | CC BY 4.0 for original contributions
import UIndLaw

/- Unrestricted induction in the restricted calculus: a cut on a single
   universally guarded statement. The premise trees are consumed at their
   original contexts and width, without moving them across any binders. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
namespace UInd
variable {g : Ctx} {K P d : Nat} {Γ : Hyps g}

private theorem introInitial (a : Form (n::g)) (f : r a+10 < K) (h : high (n::g) < K)
    (p : RTree K P d (zeroF .z::a.neg::more n Γ)) :
    RTree K P (d+4) ((initial a).neg::Γ) := by
  refine allFail (a:=(zeroF .z).imp a) (.head _) (by rw [rImp,rZero]; omega)
    (by simp only [high] at h; omega) ?_
  refine impFail (.head _) (by rw [rZero]; omega) (by omega) h (th p ?_)
  intro b i; simp only [more,List.map_cons,List.mem_cons] at i ⊢; grind only

private theorem introAdvance (a : Form (n::g)) (f : r a+10 < K) (h : high (n::g) < K)
    (q : RTree K P d (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ))) :
    RTree K P (d+8) ((advance a).neg::Γ) := by
  have h' : high (n::n::g) < K := by simp only [high] at h ⊢; omega
  let u : Form (n::n::g) := (succF (.s .z) .z).imp ((a.up n).imp (a.ren (keepArg n n)))
  have ru : r u + 3 < K := by simp only [u,rImp,rUp,rRen,rSucc]; omega
  refine allFail (a:=.all n u) (.head _) (by rw [rAll]; omega) (by simp only [high] at h; omega) ?_
  refine allFail (a:=u) (.head _) (by omega) h ?_
  refine impFail (a:=succF (.s .z) .z) (b:=(a.up n).imp (a.ren (keepArg n n))) (.head _)
    (by rw [rSucc]; omega) (by rw [rImp,rUp,rRen]; omega) h' ?_
  refine impFail (.tail _ (.head _)) (by rw [rUp]; omega) (by rw [rRen]; omega) h' (th q ?_)
  intro b i; simp only [more,List.map_cons,List.mem_cons] at i ⊢; grind only

/-- At the original tuple of parameters the guard is discharged by p and q. -/
theorem discharge (a : Form (n::g)) (x : VN g) (f : r a+2*g.length+10 < K) (h : high (n::g) < K)
    (i : (a.atV x).neg ∈ Γ)
    (p : RTree K P d (zeroF .z::a.neg::more n Γ))
    (q : RTree K P d (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ))) :
    RTree K P (d+10+2*g.length) (out (guard a) x::Γ) := by
  have z : high g < K := by simp only [high] at h; omega
  refine bindE (guard a) (fun v => v) x (.head _) (by rw [rGuard]; omega) z ?_
  have e : a.ren (put (fun v => v) x) = a.atV x :=
    ren_ext _ _ _ (by intro k v; cases v <;> rfl)
  rw [guardAt,Form.ident (prem a) _ (fun _ => rfl),e]
  refine .branch (a:=prem a) (b:=(a.atV x).neg) ⟨show r (prem a) < K by rw [rPrem]; omega,z⟩
    ⟨show r (a.atV x).neg < K by rw [rNeg,rAt]; omega,z⟩ (.head _) ?_
    (clash (.tail _ (.tail _ (.tail _ i))) (.head _))
  refine .branch (a:=initial a) (b:=advance a) ⟨show r (initial a) < K by rw [rInitial]; omega,z⟩
    ⟨show r (advance a) < K by rw [rAdvance]; omega,z⟩ (.head _) ?_ ?_
  · refine .thin (by omega : d+4 ≤ d+8) ?_ (introInitial a (by omega) h p)
    intro b j; simp only [List.mem_cons] at j ⊢; grind only
  · refine th (introAdvance a (by omega) h q) ?_
    intro b j; simp only [List.mem_cons] at j ⊢; grind only

end UInd
open UInd

/-- Induction without any free-variable restriction or formula-size assumption.
    Only rank after saturation and current context height matter. -/
theorem RTree.generalInduct {K P d : Nat} {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x : VN g)
    (f : rank (tr a)+8*g.length+80 < K) (h : high (n::g)+8 < K) (i : (a.atV x).neg ∈ Γ)
    (p : RTree K P d (zeroF .z::a.neg::more n Γ))
    (q : RTree K P d (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ))) :
    RTree K P (d+20*g.length+150) Γ := by
  have e : r a + 2*g.length + 10 < K := by unfold r; omega
  have z : high g < K := by simp only [high] at h; omega
  refine RTree.cut (out (guard a) x) ⟨show r (out (guard a) x) < K by rw [rOut,rGuard]; omega,z⟩
    ((discharge a x e (by omega) i p q).taller (by omega)) ?_
  exact (law a x e z (by omega) (.head _)).taller (by omega)

#print axioms RTree.generalInduct
end FiniteTypes
