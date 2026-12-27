-- maxilism | CC BY 4.0 for original contributions
import GOrders
import GArgs
import GExact

/- Restricted least-failure comprehension turns closure under *existing*
   exact outputs into existence of all requested guarded outputs. There is
   no assumption of an ambient output in the final conclusion. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free Ordered
variable {K H M P d W : Nat} {A : Domain}

/-- Assuming an exact output already exists is legal in a membership test.
    No assertion is made about its existence here. -/
def Admits (A : Domain) (M P d : Nat) (t : Template K H) :=
  RPrv M P d (setDef (supported A t.body) :: more (pwr t.el) (env A t.ctx)) (ok A .z)

/-- Sufficient data at an idle stage. W includes the guard syntax and
    the cost of relativizing each finite template. -/
structure OrderedFrame (A : Domain) (K H W M P d : Nat) : Prop extends Frame A K M P d where
  orders : HasOrders A K H W M P d
  scale : ∀ i, sz (A i)+8*K+200 ≤ W
  room : W+80+34*H ≤ M

def closeCost (H W d : Nat) := max d (2*W+100+46*H) + 4*H+5

private theorem slotMem {g : Ctx} {k : Lev} (x : V g k) : k ∈ g := by
  induction x with
  | z => exact .head _
  | s _ ih => exact .tail _ ih

namespace OrderedFrame

theorem slack (f : OrderedFrame A K H W M P d) (i : Lev) : sz (A i)+8*K+8*H+200 ≤ M := by
  have := f.room; have := f.scale i; omega

theorem later (f : OrderedFrame A K H W M P d) : Frame A K M P (closeCost H W d) := by
  refine ⟨f.size,fun i z => (f.witness i z).mono ?_,fun x y z => (f.down x y z).mono ?_⟩ <;>
    unfold closeCost <;> omega

theorem supportSize (f : OrderedFrame A K H W M P d) (t : Template K H) : sz (supported A t.body) ≤ W := by
  have b := f.scale n
  have j := t.size
  have h := sizeRel A (M:=W-(8*K+200)) (fun i => by have := f.scale i; omega) t.body
  unfold supported
  generalize t.body = a at *
  generalize t.el = k at *
  cases k with
  | n => exact Nat.le_trans h (by omega)
  | pwr i => have := f.scale i; simp only [wrap,sz,okSize]; omega

theorem exactSet (f : OrderedFrame A K H W M P d) (t : Template K H) :
    RPrv M P (max d (2*W+100+46*H)+4*H) (env A t.ctx) (hasSet (supported A t.body)) := by
  have h := t.room
  have b := f.scale n
  have z := f.room
  have l := t.length
  simp only [high,typeSlot] at h
  refine RPrv.mono (withOrders f.orders (by omega : high t.ctx ≤ K) l (by omega) t.ctx (by omega)
    (e:=2*W+100+46*t.ctx.length) ?_) (by omega)
  intro Δ s o
  exact fromOrders (fun x => s _ (envCovers A t.ctx x)) (fun {i} x => o i (slotMem x)) _
    (by omega) (by omega) (f.supportSize t) (by omega)

theorem solve (f : OrderedFrame A K H W M P d) (t : Template K H) (a : Admits A M P d t) :
    Solves A M P (closeCost H W d) t := by
  have h := t.room
  have b := f.scale n
  have z := f.room
  have j := f.supportSize t
  have u := f.scale t.el
  simp only [high,typeSlot] at h
  let D := max d (2*W+100+46*H)+4*H
  have le : 100 ≤ D := by unfold D; omega
  have l : sz (hasSet (supported A t.body)) ≤ M := by
    simp only [hasSet,sz,sz_setDef,typeSlot]; omega
  unfold Solves closeCost
  refine RPrv.have' (hasSet (supported A t.body)) l ((f.exactSet t).mono (by omega)) ?_
  refine RPrv.exE (.head _) (RPrv.have' (ok A .z) (by rw [okSize]; omega) ?_ ?_)
  · refine RPrv.mono (RPrv.thin a ?_) (by omega)
    intro c i
    rcases List.mem_cons.mp i with rfl|i
    · exact .head _
    · exact .tail _ (.tail _ i)
  · exact (exactGuardSmall t.body (.tail _ (.head _)) (.head _)).mono (by omega)

end OrderedFrame
#print axioms OrderedFrame.exactSet
#print axioms OrderedFrame.solve
end FiniteTypes.Guard
