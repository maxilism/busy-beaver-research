-- maxilism | CC BY 4.0 for original contributions
import HighInduct

/- The numerical counterexample class is closed. Its minimum is available
   even in a context with high parameters. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {M P d : Nat} {Γ : Hyps g}

theorem baseFree (w : 100 ≤ M) : RPrv M P 81 Γ (wo numbers numberOrder) := by
  let A : Form (n::g) := .ar fun _ => True
  have lo : Low 3 (counter A natOrder) :=
    ⟨[],counter numbers numberOrder,nilR,by decide,rfl⟩
  have c : sz (counter A natOrder) ≤ 16 :=
    Nat.le_trans (counterSize _ _) (by change 16 ≤ 16; decide)
  have s : sz (minimum (counter A natOrder) natOrder) ≤ M := by
    refine Nat.le_trans (minBound _ _) ?_
    change max 3 (max (sz (counter A natOrder)) 0) + 11 ≤ M
    omega
  refine RPrv.have' _ s ((natLeastLow _ lo (by omega)).mono (by decide)) ?_
  exact fromCounter A natOrder (by change 53 ≤ M; omega) (.head _)

theorem inductFree (a : Form (n::g)) (x : VN g)
    (l : max 121 (max (high g) (sz a)) + 100 + 16*g.length ≤ M)
    (p : RPrv M P d (zeroF .z::more n Γ) a)
    (q : RPrv M P d (succF (.s .z) .z::a.up n::more n (more n Γ))
      (a.ren (keepArg n n))) : RPrv M P (d+201+6*g.length) Γ (a.atV x) := by
  have s : sz (wo (g:=g) numbers numberOrder) ≤ M :=
    Nat.le_trans (woSize _ _) (by change max (max 0 0) 3 + 20 ≤ M; omega)
  rw [show d+201+6*g.length = d+200+6*g.length+1 by omega]
  refine RPrv.have' _ s ((baseFree (by omega)).mono (by omega)) ?_
  refine inductAny a x (.head _) l (p.thin ?_) (q.thin ?_)
  · intro b i
    rcases List.mem_cons.mp i with rfl|i
    · exact .head _
    · exact .tail _ (.tail _ i)
  · intro b i
    rcases List.mem_cons.mp i with rfl|i
    · exact .head _
    rcases List.mem_cons.mp i with rfl|i
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ i))

#print axioms inductFree
end FiniteTypes.Ordered.High
