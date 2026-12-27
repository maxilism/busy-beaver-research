-- maxilism | CC BY 4.0 for original contributions
import GData

/-! Guarded collection in hzyhhzy's measured calculus. We check the
    comprehension goal in the small guard-only context. The ambient
    hypotheses can be arbitrarily large: weakening happens at RTree. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free
variable {g : Ctx} {k : Lev} {A : Domain} {K H M P d e : Nat}

/-- Depth and slots are enough, without a bound on free variable levels. -/
theorem sizeDepthSlots (a : Form g) : sz a ≤ dep a + slots a := by
  induction a with
  | ar | mem => simp only [sz,dep,slots,Nat.zero_add,Nat.le_refl]
  | neg _ ih | conj _ _ ih j | ex _ _ ih => simp only [sz,dep,slots]; omega

theorem bodySize (a : Form (k::g)) (j : 4*slots a < K) (p : 2*dep a ≤ K) : sz a ≤ 2*K := by
  have := sizeDepthSlots a; omega

theorem Template.goalSize (t : Template K H) (f : Frame A K M P d) : sz (t.goal A) ≤ M := by
  have h := t.room
  have s := t.size
  have b := f.size n
  have c : ∀ i, sz (A i) ≤ M-(8*K+180) := fun i => by have := f.size i; omega
  refine Nat.le_trans (sizeRel A c (.ex (pwr t.el) (setDef t.body))) ?_
  simp only [high,typeSlot] at h
  simp only [sz,sz_setDef,typeSlot]; omega

theorem Template.smallEnv (t : Template K H) (f : Frame A K M P d) : Small M (env A t.ctx) := by
  have h := t.room
  have b := f.size n
  simp only [high] at h
  refine ⟨by omega, by omega, ?_⟩
  intro a m
  obtain ⟨i,x,rfl⟩ := envItem A m
  rw [okSize]
  have := f.size i; omega

private theorem useGoal {Δ : Hyps g} {B C : Form (k::g)}
    (q : RTree (wid M) P e (B::C::more k Δ)) :
    RTree (wid M) P (e+2) (Form.ex k (B.conj C)::Δ) := by
  refine .fresh (a:=B.conj C) (.head _) (.pair (a:=B) (b:=C) (.head _) (q.thin (Nat.le_refl _) ?_))
  intro a m
  rcases List.mem_cons.mp m with rfl|m
  · exact .head _
  rcases List.mem_cons.mp m with rfl|m
  · exact .tail _ (.head _)
  obtain ⟨u,i,rfl⟩ := List.mem_map.mp m
  exact .tail _ (.tail _ (.tail _ (more_mem _ (.tail _ i))))

/-- One cut with two branches: the guard-only proof on the negative
    side, and fresh variable followed by conjunction on the positive. -/
theorem collectTight (t : Template K H) {Δ : Hyps t.ctx} (f : Frame A K M P d)
    (s : Solves A M P d t) (c : Covers A Δ)
    (q : RTree (wid M) P e (ok A .z :: rel A (setDef t.body) :: more (pwr t.el) Δ)) :
    RTree (wid M) P (max d (e+2) + 1) Δ := by
  have sm := t.smallEnv f
  have z := t.goalSize f
  refine .cut (t.goal A) (sm.fit z) ((useGoal q).taller (Nat.le_max_right _ _))
    ((s sm z).thin (Nat.le_max_left _ _) ?_)
  intro a m
  rcases List.mem_cons.mp m with rfl|m
  · exact .head _
  obtain ⟨i,x,rfl⟩ := envItem A m
  exact .tail _ (c x)

theorem collect (t : Template K H) {Δ : Hyps t.ctx} (f : Frame A K M P d)
    (s : Solves A M P d t) (c : Covers A Δ)
    (q : RTree (wid M) P e (ok A .z :: rel A (setDef t.body) :: more (pwr t.el) Δ)) :
    RTree (wid M) P (max d e + 5) Δ :=
  (collectTight t f s c q).taller (by omega)

#print axioms bodySize
#print axioms collect
end FiniteTypes.Guard
