-- maxilism | CC BY 4.0 for original contributions
import HighMany
import HighSelect

/- High arguments have to belong to ordered domains. At each step
   the failing instances are minimized in one such domain. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {k i : Lev} {Γ : Hyps h} {M P B d W m : Nat}

/-- The free parameters consist of low variables and m ordered arguments.
    Each argument can use its own alphabet and comparison. -/
inductive Args (Γ : Hyps h) (k : Lev) (B : Nat) : {g : Ctx} → Ren g h → Nat → Prop where
  | low {g : Ctx} (ρ : Ren g h) (l : high g ≤ typeSlot k) : Args Γ k B ρ 0
  | arg {g : Ctx} {i : Lev} {m : Nat} {ρ : Ren g h} {S : Form [pwr i]} {T : Form [pwr i,pwr i]}
      {x : V h (pwr i)} (tail : Args Γ k B ρ m)
      (o : OrderedOn Γ S T) (a : allowed S x ∈ Γ) (b : scale S T ≤ B) :
      Args Γ k B (put ρ x) (m+1)

theorem OrderedOn.fromRemoved {S : Form [pwr i]} {T : Form [pwr i,pwr i]}
    (o : OrderedOn Γ S T) (a : Form (k::pwr i::h))
    (b : scale S T ≤ W) (c : typeSlot k ≤ W) (l : high h ≤ W) (s : sz a ≤ W)
    (w : W + 80 + 16*h.length ≤ M)
    (v : RPrv M P d Γ (hasSet (removeArg S T a))) :
    RPrv M P (max d (2*W+94+6*h.length)+2) Γ (total (allowed S .z) a) := by
  let A := allowed S (.z : V (pwr i::h) (pwr i))
  let L := order (g:=h) T
  let F := first (bad A a) L
  have r : sz A = sz S := sz_ren _ _
  have q : sz L = sz T := sz_ren _ _
  have y : size A a L ≤ W := by unfold size; unfold scale limit at b; simp only [typeSlot] at b; omega
  have u : sz (hasSet a) ≤ W+8 := by simp only [hasSet,sz,sz_setDef,typeSlot]; omega
  have z : sz (hasSet (removeArg S T a)) ≤ M := by
    have e := removeSize S T a
    simp only [hasSet,sz,sz_setDef,typeSlot]; omega
  have t := minCost A a L
  have depA := dep_sz a
  have m : RPrv M P (90+6*h.length) Γ (minimum (bad A a) L) := by
    exact manyMin S T (hasSet a).neg (by simp only [sz]; omega) o.least
  refine RPrv.have' _ z (v.mono (by omega)) ?_
  refine RPrv.have' _ (Nat.le_trans t.2.1 (by omega))
    ((m.thin fun _ h => .tail _ h).mono (by omega)) ?_
  have ab : antisymmetric L ∈ Γ := o.antisymm
  exact (solveFrom A F a (.tail _ (.head _)) (by unfold F; omega)
    (select A a L (.tail _ (.tail _ ab)) (.head _))).mono (by omega)

theorem Args.collect {ρ : Ren g h} (args : Args Γ k B (@ρ) m)
    (a : Form (k::g)) (b : B ≤ W) (c : typeSlot k ≤ W) (l : high h ≤ W) (s : sz a ≤ W)
    (w : W + 80 + 16*h.length + 18*m ≤ M) :
    RPrv M P (2*W+100+6*h.length+40*m) Γ (hasSet (a.ren (lift k ρ))) := by
  induction args generalizing W with
  | low ρ lo =>
    refine RPrv.mono (d:=2) ?_ (by omega)
    refine RPrv.collectI _ ⟨_,a,ρ,lo,rfl⟩ (by rw [sz_ren]; omega) (RPrv.exHere ?_)
    exact RPrv.hyp (.head _)
  | @arg g i m ρ S T x tail o e u ih =>
    have v := ih (removeArg S T a) (W:=W+18) (by omega) (by omega) (by omega)
      (Nat.le_trans (removeSize _ _ _) (by omega)) (by omega)
    rw [removeRen] at v
    let A := allowed S (.z : V (pwr i::h) (pwr i))
    let a' := binary a ρ
    have z : sz a' ≤ W := by unfold a' binary; rw [sz_ren]; exact s
    have q := o.fromRemoved a' (by omega : scale S T ≤ W) c l z (by omega) v
    have r : sz (total A a') ≤ M := by
      have j : sz A = sz S := sz_ren _ _
      unfold scale limit at u
      simp only [total,sz_all,sz_imp,hasSet,sz,sz_setDef,typeSlot]
      simp only [typeSlot] at u
      omega
    refine RPrv.mono (d:=2*W+100+6*h.length+40*m+39+1) ?_ (by omega)
    refine RPrv.have' _ r (q.mono (by omega)) ?_
    exact (useTotal S a ρ x (.tail _ e) (.head _)).mono (by omega)

#print axioms Args.collect
end FiniteTypes.Ordered.High
