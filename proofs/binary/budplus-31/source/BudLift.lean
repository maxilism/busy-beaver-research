-- maxilism | CC BY 4.0
import BudPhysical
import BudTherm33b

/- On the infinite blank tape the two right lists describe the same board. -/
namespace Bud
open SafeL Deep.Seed
open SafeL.HotB.Transfer33b (anchor view zero_nth)
set_option autoImplicit false

theorem padReach {t : Table} {n q : Nat} {l : Band} {c : Cfg}
    (h : Reach t n (R q l [0,0]) c) : Reach t n (R q l []) c := by
  intro x
  have eq : view x (R q l []) = view x (R q l [0,0]) := by
    change view x (R q l (List.replicate 0 0)) = view x (R q l (List.replicate 2 0))
    funext p
    simp only [view,R,zero_nth]
  have a : anchor x (R q l []) = anchor x (R q l [0,0]) := by
    unfold anchor
    rw [eq]
    rfl
  rw [a]
  exact h x

#print axioms padReach
end Bud

namespace Bud
open SafeL SafeL.HotB Deep.Seed
open SafeL.HotB.Transfer33b (anchor Binary paint_binary)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def index (q : Nat) := if q=42 then 1 else if q=11 then 3 else if q=12 then 2 else if q=22 then 0
  else if 23 ≤ q ∧ q ≤ 27 ∨ q=16 then Transfer33b.rename q - 2 else Transfer33b.rename q - 1

def fits (q : Fin 43) (a : Fin 2) : Bool :=
  match SafeL.Bud.core q.val a.val with
  | none => true
  | some (w,b,y) => decide (5 ≤ q.val →
      physical (index q.val) a.val = some (w,b,index y) ∧ 5 ≤ y)

theorem compatible : ∀ q a, fits q a = true := by decide

def transfer (c : Cfg) : Cfg := ⟨index c.q,c.l,c.r⟩
theorem act {q a w y : Nat} {b : Bool}
    (h : SafeL.Bud.op q a = some (w,b,y)) :
    5 ≤ q → physical (index q) a = some (w,b,index y) ∧ 5 ≤ y := by
  unfold SafeL.Bud.op at h
  split at h
  · rename_i ht
    have z := compatible ⟨q,ht.1⟩ ⟨a,ht.2⟩
    simp [fits,h] at z
    intro A
    exact z.resolve_left (Nat.not_lt.mpr A)
  · contradiction

theorem lift {n : Nat} {c d : Cfg} (p : SafeL.Bud.RightTime.Exact n c d)
    (hc : 5 ≤ c.q) : Reach physical n (transfer c) (transfer d) := by
  induction p with
  | refl => exact fun x => ⟨x,.refl _⟩
  | pad _ ih => exact padReach (ih hc)
  | @cons a b c n e _ ih =>
    have mid : step physical (transfer a) = some (transfer b) ∧ 5 ≤ b.q := by
      unfold SafeL.Bud.tick at e
      cases v : SafeL.Bud.op a.q (a.r.headD 0) with
      | none => rw [v] at e; contradiction
      | some z =>
        obtain ⟨w,d,q⟩ := z
        obtain ⟨s,hq⟩ := act v hc
        rw [v] at e
        unfold step transfer
        dsimp only
        rw [s]
        cases d <;> cases e <;> exact ⟨rfl,hq⟩
    intro x
    obtain ⟨y,s⟩ := coordinate mid.1 x
    obtain ⟨z,j⟩ := ih mid.2 y
    exact ⟨z,.cons s j⟩

def validRow (q : Fin 32) (a : Fin 2) : Bool :=
  match physical q.val a.val with
  | none => decide (q.val = 31)
  | some (w,_,k) => decide (q.val < 31 ∧ w < 2 ∧ k ≤ 31 ∧
      (k = 31 ↔ q.val = 1 ∧ a.val = 0))

theorem checked : ∀ q a, validRow q a = true := by decide

theorem binary {n : Nat} {a b : Transfer33b.Board} (p : Walk physical n a b)
    (h : Binary a) (hq : a.q ≤ 31) : Binary b := by
  induction p with
  | refl => exact h
  | @cons n a b c e _ ih =>
    have v := checked ⟨a.q,by omega⟩ ⟨a.tape a.x,h _⟩
    unfold next at e
    cases z : physical a.q (a.tape a.x) with
    | none => rw [z] at e; contradiction
    | some y =>
      obtain ⟨w,d,q⟩ := y
      rw [z] at e
      cases e
      simp only [validRow,z,decide_eq_true_eq] at v
      exact ih (paint_binary h v.2.1 _ _) v.2.2.1

#print axioms lift
#print axioms binary
end Bud
