-- maxilism | CC BY 4.0 for original contributions
import GData
import HighCollect

/- Given closed order laws, expose orders for a mixed list of parameters.
   The costs are additive in the number of slots. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free Ordered.High
variable {g : Ctx} {K H M P W d e : Nat} {Γ Δ : Hyps g} {A : Domain}

/-- Only closed definitions may be used. An order at sort i is needed
    only up to K and in a context already bounded in size. -/
def HasOrders (A : Domain) (K H W M P d : Nat) :=
  ∀ {g : Ctx}, high g ≤ K → g.length ≤ H → ∀ (i : Lev), typeSlot (pwr i) ≤ K →
    ∃ T : Form [pwr i,pwr i], scale (A i) T ≤ W ∧ RPrv M P d (g:=g) [] (good (A i) T)

def HasOrder (A : Domain) (W : Nat) (Γ : Hyps g) (i : Lev) :=
  ∃ T : Form [pwr i,pwr i], OrderedOn Γ (A i) T ∧ scale (A i) T ≤ W

theorem getOrder {i : Lev} (o : HasOrder A W Γ i) (s : ∀ a ∈ Γ, a ∈ Δ) : HasOrder A W Δ i := by
  obtain ⟨T,u,v⟩ := o
  exact ⟨T,⟨s _ u.trans, s _ u.antisymm, s _ u.least⟩,v⟩

private theorem openGood {t : Lev} {S : Form [t]} {T : Form [t,t]} {c : Form g}
    (a : good S T ∈ Γ)
    (r : ∀ {Δ : Hyps g}, (∀ b ∈ Γ, b ∈ Δ) → OrderedOn Δ S T → RPrv M P d Δ c) :
    RPrv M P (d+3) Γ c := by
  unfold good at a
  refine RPrv.andE a (RPrv.andE (.tail _ (.head _)) (RPrv.andE (.tail _ (.head _)) ?_))
  exact r (fun _ m => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ m))))))
    ⟨.tail _ (.tail _ (.head _)),.head _,.tail _ (.head _)⟩

theorem withOrders (o : HasOrders A K H W M P d) (b : high g ≤ K) (l : g.length ≤ H)
    (w : W + 23 ≤ M) {c : Form g} (ks : Ctx) (z : high ks ≤ K)
    (r : ∀ {Δ : Hyps g}, (∀ a ∈ Γ, a ∈ Δ) → (∀ i, pwr i ∈ ks → HasOrder A W Δ i) → RPrv M P e Δ c) :
    RPrv M P (max d e + 4*ks.length) Γ c := by
  induction ks generalizing Γ with
  | nil => exact (r (fun _ m => m) (fun _ m => nomatch m)).mono (by omega)
  | cons k ks ih =>
    simp only [high] at z
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    cases k with
    | n =>
      refine RPrv.mono (ih (Γ:=Γ) (by omega) ?_) (by omega)
      intro Δ s t
      exact r s (fun i m => t i (by simpa using m))
    | pwr i =>
      obtain ⟨T,u,p⟩ := o b l i (by omega)
      refine RPrv.have' (good (A i) T) (Nat.le_trans (goodSize _ _) (by omega))
        ((p.thin fun _ m => nomatch m).mono (by omega)) (openGood (.head _) ?_)
      intro Δ s a
      refine ih (Γ:=Δ) (by omega) ?_
      intro Θ t q
      refine r (fun _ m => t _ (s _ (.tail _ m))) ?_
      intro j m
      rcases List.mem_cons.mp m with h|h
      · cases h; exact getOrder ⟨T,a,u⟩ t
      · exact q j h

#print axioms withOrders
end FiniteTypes.Guard
