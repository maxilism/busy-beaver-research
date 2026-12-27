-- maxilism | CC BY 4.0 for original contributions
import Subst

/- Small RTree rules at fixed rank and height. No formula-size or slot
   condition is needed. Use only rank after saturation and context height. -/
set_option autoImplicit false
namespace FiniteTypes.UInd
open Lev BBZ.Free
variable {g h : Ctx} {k : Lev} {K P d : Nat} {Γ Δ : Hyps g}

def r (a : Form g) := rank (tr a)
theorem rRen (a : Form g) (ρ : Ren g h) : r (a.ren ρ) = r a := by rw [r,tr_ren,rank_ren]; rfl
theorem rUp (a : Form g) (k : Lev) : r (a.up k) = r a := rRen a _
theorem rAt (a : Form (k::g)) (x : V g k) : r (a.atV x) = r a := rRen a _
theorem rNeg (a : Form g) : r a.neg = r a + 1 := rfl
theorem rAll (a : Form (k::g)) : r (.all k a) = r a + 2 := rfl
theorem rConj (a b : Form g) : r (a.conj b) = max (r a) (r b) := rfl
theorem rImp (a b : Form g) : r (a.imp b) = max (r a) (r b + 1) + 1 := rfl
theorem rZero (x : VN g) : r (zeroF x) = 0 := rfl
theorem rSucc (x y : VN g) : r (succF x y) = 0 := rfl

theorem th (p : RTree K P d Δ) (s : ∀ a, a ∈ Δ → a ∈ Γ) : RTree K P d Γ :=
  p.thin (Nat.le_refl _) s

theorem clash {a : Form g} (i : a ∈ Γ) (j : a.neg ∈ Γ) : RTree K P d Γ :=
  (RTree.clash a i j).taller (Nat.zero_le _)

theorem allUse {a : Form (k::g)} (i : Form.all k a ∈ Γ) (x : V g k)
    (f : r a + 1 < K) (z : high g < K) (p : RTree K P d (a.atV x::Γ)) : RTree K P (d+2) Γ := by
  refine .useAt (a:=a.neg) x ⟨show r (a.neg.atV x) < K by rw [rAt,rNeg]; exact f,z⟩ i
    (.dn (a:=a.atV x) ⟨show r (a.atV x) < K by rw [rAt]; omega,z⟩ (.head _) (th p ?_))
  intro b j; simp only [List.mem_cons] at *; grind only

theorem allFail {a : Form (k::g)} (i : (Form.all k a).neg ∈ Γ)
    (f : r a + 1 < K) (z : high g < K) (p : RTree K P d (a.neg::more k Γ)) : RTree K P (d+2) Γ := by
  refine .dn (a:=.ex k a.neg) ⟨f,z⟩ i (.fresh (a:=a.neg) (.head _) (th p ?_))
  intro b j; simp only [more,List.map_cons,List.mem_cons] at *; grind only

theorem impFail {a b : Form g} (i : (a.imp b).neg ∈ Γ)
    (f : r a < K) (w : r b + 1 < K) (z : high g < K)
    (p : RTree K P d (a::b.neg::Γ)) : RTree K P (d+2) Γ := by
  refine .dn (a:=a.conj b.neg) ⟨Nat.max_lt.mpr ⟨f,w⟩,z⟩ i
    (.pair (a:=a) (b:=b.neg) (.head _) (th p ?_))
  intro c j; simp only [List.mem_cons] at *; grind only

theorem mp {a b : Form g} (i : a.imp b ∈ Γ) (j : a ∈ Γ)
    (f : r a < K) (w : r b + 1 < K) (z : high g < K)
    (p : RTree K P d (b::Γ)) : RTree K P (d+2) Γ := by
  refine .branch (a:=a) (b:=b.neg) ⟨f,z⟩ ⟨w,z⟩ i (clash (.tail _ j) (.head _))
    (.dn (a:=b) ⟨show r b < K by omega,z⟩ (.head _) (th p ?_))
  intro c t; simp only [List.mem_cons] at *; grind only

/-- Instantiate a renamed universal quantifier using a variable in the target context. -/
theorem allUseAt {Γ : Hyps h} (a : Form (k::g)) (ρ : Ren g h) (x : V h k)
    (i : (Form.all k a).ren ρ ∈ Γ) (f : r a + 1 < K) (z : high h < K)
    (p : RTree K P d (a.ren (put ρ x)::Γ)) : RTree K P (d+2) Γ := by
  refine allUse (a:=a.ren (lift k ρ)) i x (by rw [rRen]; exact f) z ?_
  have t : (a.ren (lift k ρ)).atV x = a.ren (put ρ x) :=
    Form.comp _ _ _ _ (by intro j v; cases v <;> rfl)
  rw [t]; exact p

end FiniteTypes.UInd
