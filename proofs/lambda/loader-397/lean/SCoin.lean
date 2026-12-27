-- maxilism | CC BY 4.0 for original contributions
import SData

/- Congruence in the measured calculus: use the outer equivalence's
   budget for each internal cut, including beneath binders. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g : Ctx} {i : Lev} {M P d : Nat} {Γ : Hyps g}
variable {a b c e : Form g}

theorem sameCoin (a : Form g) : RPrv M P (d+3) Γ (a.iffF a) :=
  .iffI (.hyp (.head _)) (.hyp (.head _))

theorem negCoin (p : RPrv M P d Γ (a.iffF b)) : RPrv M P (d+8) Γ (a.neg.iffF b.neg) := by
  intro s z
  have h : sz (a.iffF b) ≤ M := by simp only [sz_iff,sz] at z ⊢; omega
  refine RPrv.have' _ h (p.mono (by omega)) (RPrv.iffI ?_ ?_) s z
  · exact .negI (.negE (.tail _ (.head _)) (.iff2 (.tail _ (.tail _ (.head _))) (.hyp (.head _))))
  · exact .negI (.negE (.tail _ (.head _)) (.iff1 (.tail _ (.tail _ (.head _))) (.hyp (.head _))))

theorem andCoin (p : RPrv M P d Γ (a.iffF b)) (q : RPrv M P d Γ (c.iffF e)) :
    RPrv M P (d+10) Γ ((a.conj c).iffF (b.conj e)) := by
  intro s z
  have h : sz (a.iffF b) ≤ M := by simp only [sz_iff,sz] at z ⊢; omega
  have l : sz (c.iffF e) ≤ M := by simp only [sz_iff,sz] at z ⊢; omega
  refine RPrv.have' _ h (p.mono (by omega)) (RPrv.have' _ l
    ((q.thin fun _ i => .tail _ i).mono (by omega)) (RPrv.iffI ?_ ?_)) s z
  · refine .andE (.head _) (.andI ?_ ?_)
    · exact .iff1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _))
    · exact .iff1 (.tail _ (.tail _ (.tail _ (.head _)))) (.hyp (.tail _ (.head _)))
  · refine .andE (.head _) (.andI ?_ ?_)
    · exact .iff2 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _))
    · exact .iff2 (.tail _ (.tail _ (.tail _ (.head _)))) (.hyp (.tail _ (.head _)))

variable {A B : Form (i::g)}

theorem exCoin (p : RPrv M P d (more i Γ) (A.iffF B)) : RPrv M P (d+9) Γ ((Form.ex i A).iffF (.ex i B)) := by
  intro s z
  have h : sz (A.iffF B) ≤ M := by simp only [sz_iff,sz] at z ⊢; omega
  refine RPrv.iffI ?_ ?_ s z
  · refine .exE (.head _) (.exHere (.have' _ h ?_ (.iff1 (.head _) (.hyp (.tail _ (.head _))))) )
    exact (p.thin fun _ x => .tail _ (.tail _ x)).mono (by omega)
  · refine .exE (.head _) (.exHere (.have' _ h ?_ (.iff2 (.head _) (.hyp (.tail _ (.head _))))) )
    exact (p.thin fun _ x => .tail _ (.tail _ x)).mono (by omega)

theorem setCoin (x : V g (pwr i)) (p : RPrv M P d (more i Γ) (A.iffF B)) :
    RPrv M P (d+16) Γ ((IsSet x A).iffF (IsSet x B)) := by
  intro s z
  have h : sz (A.iffF B) ≤ M := by simp only [sz_iff,sz_IsSet] at z ⊢; omega
  refine RPrv.iffI ?_ ?_ s z
  · refine .allI (.have' _ h ?_ (.iffI ?_ ?_))
    · exact (p.thin fun _ x => .tail _ x).mono (by omega)
    · refine .iff1 (.tail _ (.head _)) ?_
      have e := more_mem i (List.Mem.head (a:=IsSet x A) Γ)
      rw [IsSet_up] at e
      refine cast (congrArg (RPrv M P _ _) (again A)) ?_
      exact .setE (.tail _ (.tail _ e)) .z (.hyp (.head _))
    · have e := more_mem i (List.Mem.head (a:=IsSet x A) Γ)
      rw [IsSet_up] at e
      refine .setI (.tail _ (.tail _ e)) .z ?_
      rw [show (A.ren (lift i (wk i))).atV .z = A from again A]; exact .iff2 (.tail _ (.head _)) (.hyp (.head _))
  · refine .allI (.have' _ h ?_ (.iffI ?_ ?_))
    · exact (p.thin fun _ x => .tail _ x).mono (by omega)
    · refine .iff2 (.tail _ (.head _)) ?_
      have e := more_mem i (List.Mem.head (a:=IsSet x B) Γ)
      rw [IsSet_up] at e
      refine cast (congrArg (RPrv M P _ _) (again B)) ?_
      exact .setE (.tail _ (.tail _ e)) .z (.hyp (.head _))
    · have e := more_mem i (List.Mem.head (a:=IsSet x B) Γ)
      rw [IsSet_up] at e
      refine .setI (.tail _ (.tail _ e)) .z ?_
      rw [show (B.ren (lift i (wk i))).atV .z = B from again B]; exact .iff1 (.tail _ (.head _)) (.hyp (.head _))

#print axioms setCoin
end FiniteTypes.Birth
