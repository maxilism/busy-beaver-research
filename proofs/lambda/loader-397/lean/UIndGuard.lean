-- maxilism | CC BY 4.0 for original contributions
import UIndBind

/- For each parameter tuple, the base and successor statements become
   hypotheses of the strengthened predicate. -/
set_option autoImplicit false
namespace FiniteTypes.UInd
open Lev BBZ.Free
variable {g h : Ctx} {K P d : Nat} {Γ : Hyps h}

def initial (a : Form (n::g)) : Form g := Form.all n ((zeroF .z).imp a)
def advance (a : Form (n::g)) : Form g := Form.all n (.all n
  ((succF (.s .z) .z).imp ((a.up n).imp (a.ren (keepArg n n)))))
def prem (a : Form (n::g)) : Form g := (initial a).conj (advance a)
def guard (a : Form (n::g)) : Form (n::g) := ((prem a).up n).imp a

theorem rInitial (a : Form (n::g)) : r (initial a) = r a+4 := by
  simp only [initial,rAll,rImp,rZero]; omega

theorem rAdvance (a : Form (n::g)) : r (advance a) = r a+8 := by
  simp only [advance,rAll,rImp,rSucc,rRen,rUp]; omega

theorem rPrem (a : Form (n::g)) : r (prem a) = r a+8 := by
  simp only [prem,rConj,rInitial,rAdvance]; omega

theorem rGuard (a : Form (n::g)) : r (guard a) = r a+9 := by
  simp only [guard,rImp,rUp,rPrem]; omega

theorem guardAt (a : Form (n::g)) (ρ : Ren g h) (x : VN h) :
    (guard a).ren (put ρ x) = ((prem a).ren ρ).imp (a.ren (put ρ x)) := by
  simp only [guard,Form.imp,Form.up,Form.ren,ren_ren]; rfl

/-- Contradiction at zero, under any parameter substitution. -/
theorem baseClash (a : Form (n::g)) (ρ : Ren g h) (x : VN h) (f : r a + 10 < K) (z : high h < K)
    (b : zeroF x ∈ Γ) (i : (prem a).ren ρ ∈ Γ) (j : (a.ren (put ρ x)).neg ∈ Γ) : RTree K P 5 Γ := by
  refine .pair (a:=(initial a).ren ρ) (b:=(advance a).ren ρ) i ?_
  refine allUseAt ((zeroF .z).imp a) ρ x (.head _) (by rw [rImp,rZero]; omega) z ?_
  refine mp (a:=zeroF x) (b:=a.ren (put ρ x)) (.head _) (.tail _ (.tail _ (.tail _ b)))
    (by rw [rZero]; omega) (by rw [rRen]; omega) z ?_
  exact clash (.head _) (.tail _ (.tail _ (.tail _ (.tail _ j))))

/-- Contradiction across a successor, under any parameter substitution. -/
theorem stepClash (a : Form (n::g)) (ρ : Ren g h) (x y : VN h) (f : r a + 10 < K) (z : high h < K)
    (s : succF x y ∈ Γ) (i : (prem a).ren ρ ∈ Γ) (j : a.ren (put ρ x) ∈ Γ)
    (v : (a.ren (put ρ y)).neg ∈ Γ) : RTree K P 9 Γ := by
  let u : Form (n::n::g) := (succF (.s .z) .z).imp ((a.up n).imp (a.ren (keepArg n n)))
  have ru : r u + 3 < K := by simp only [u,rImp,rUp,rRen,rSucc]; omega
  have e : u.ren (put (put ρ x) y) =
      (succF x y).imp ((a.ren (put ρ x)).imp (a.ren (put ρ y))) := by
    have t : (a.ren (keepArg n n)).ren (put (put ρ x) y) = a.ren (put ρ y) :=
      Form.comp _ _ _ _ (by intro k v; cases v <;> rfl)
    simp only [u,Form.imp,Form.ren,t]
    rw [Form.up,ren_ren]; rfl
  refine .pair (a:=(initial a).ren ρ) (b:=(advance a).ren ρ) i ?_
  refine allUseAt (.all n u) ρ x (.tail _ (.head _)) (by rw [rAll]; omega) z ?_
  refine allUseAt u (put ρ x) y (.head _) (by omega) z ?_
  rw [e]
  refine mp (.head _) (.tail _ (.tail _ (.tail _ (.tail _ s)))) (by rw [rSucc]; omega)
    (by rw [rImp,rRen,rRen]; omega) z ?_
  refine mp (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ j))))) (by rw [rRen]; omega)
    (by rw [rRen]; omega) z ?_
  exact clash (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ v))))))

end FiniteTypes.UInd
