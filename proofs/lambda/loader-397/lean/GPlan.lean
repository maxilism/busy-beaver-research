-- maxilism | CC BY 4.0 for original contributions
import GWire

/- A proof in Prop is not an executable list. Induction here produces
   a bounded list existentially, with the translation uniform over all
   future closed guards discharging its instances. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free
variable {g h l : Ctx} {k i : Lev} {K H M P d e d' : Nat} {Γ Δ : Hyps g} {A : Domain}

def cost (H e d : Nat) := e + (20*H+400)*(d+1)

theorem costSucc : cost H e (d+1) = cost H e d + 20*H+400 := by
  unfold cost; rw [Nat.mul_succ]; omega

theorem costBase : e+400 ≤ cost H e d := by
  unfold cost; rw [Nat.mul_succ]; omega

theorem costMono (j : d ≤ d') : cost H e d ≤ cost H e d' :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ j)) _

def Pass (A : Domain) (K H M P e d : Nat) (Γ : Hyps g) :=
  ∀ {Δ : Hyps g}, Wire A K Γ Δ → RTree (wid M) P (cost H e d) Δ

def Plan (K H P d : Nat) (Γ : Hyps g) : Prop :=
  ∃ L : List (Template K H), L.length ≤ 2^d ∧
    ∀ {A M e}, Frame A K M P e → (∀ i, sz (A i)+8*K+8*H+200 ≤ M) →
    (∀ t ∈ L, Solves A M P e t) → Pass A K H M P e d Γ

namespace Plan

theorem pure (p : ∀ {A M e}, Frame A K M P e → (∀ i, sz (A i)+8*K+8*H+200 ≤ M) → Pass A K H M P e d Γ) :
    Plan K H P d Γ := ⟨[],Nat.zero_le _,fun f m _ => p f m⟩

theorem one {Θ : Hyps h} (p : Plan K H P d Θ) (j : d ≤ d')
    (u : ∀ {A M e}, Frame A K M P e → (∀ i, sz (A i)+8*K+8*H+200 ≤ M) → Pass A K H M P e d Θ → Pass A K H M P e d' Γ) :
    Plan K H P d' Γ := by
  obtain ⟨L,b,q⟩ := p
  exact ⟨L,Nat.le_trans b (Nat.pow_le_pow_right (by decide) j),fun f m s => u f m (q f m s)⟩

theorem two {Θ : Hyps h} {Ξ : Hyps l} (p : Plan K H P d Θ) (q : Plan K H P d Ξ)
    (u : ∀ {A M e}, Frame A K M P e → (∀ i, sz (A i)+8*K+8*H+200 ≤ M) → Pass A K H M P e d Θ → Pass A K H M P e d Ξ →
      Pass A K H M P e (d+1) Γ) : Plan K H P (d+1) Γ := by
  obtain ⟨L,b,r⟩ := p
  obtain ⟨T,c,s⟩ := q
  refine ⟨L++T,?_,fun f m z => u f m (r f m (fun t h => z t (List.mem_append_left _ h)))
    (s f m (fun t h => z t (List.mem_append_right _ h)))⟩
  rw [List.length_append,Nat.pow_succ]; omega

theorem request {Θ : Hyps h} (p : Plan K H P d Θ) (t : Template K H)
    (u : ∀ {A M e}, Frame A K M P e → (∀ i, sz (A i)+8*K+8*H+200 ≤ M) → Solves A M P e t → Pass A K H M P e d Θ →
      Pass A K H M P e (d+1) Γ) : Plan K H P (d+1) Γ := by
  obtain ⟨L,b,r⟩ := p
  refine ⟨t::L,?_,fun f m z => u f m (z t (.head _)) (r f m (fun _ h => z _ (.tail _ h)))⟩
  have := Nat.one_le_pow d 2 (by decide)
  rw [List.length_cons,Nat.pow_succ]; omega
end Plan

/-- One extra rule fits in one source step. -/
theorem grow (t : RTree (wid M) P (cost H e d+1) Δ) : RTree (wid M) P (cost H e (d+1)) Δ :=
  t.taller (by rw [costSucc]; omega)

#print axioms Plan.two
end FiniteTypes.Guard
