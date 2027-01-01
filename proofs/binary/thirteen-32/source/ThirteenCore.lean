-- maxilism | CC BY 4.0
import ThirteenPhysical

namespace Thirteen
open SafeL SafeL.HotB Deep.Seed
open SafeL.HotB.Transfer33b (anchor Binary paint_binary)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def index (q : Nat) :=
  let i := Transfer33b.rename q - 1
  if i = 17 then 0 else if i = 0 then 17 else i

def fits (q : Fin 42) (a : Fin 2) : Bool :=
  match HotB.core q.val a.val with
  | none => true
  | some (w,b,y) => decide (5 ≤ q.val →
      physical (index q.val) a.val = some (w,b,index y) ∧ 5 ≤ y)

theorem compatible : ∀ q a, fits q a = true := by decide

def transfer (c : Cfg) : Cfg := ⟨index c.q,c.l,c.r⟩
theorem act {q a w y : Nat} {b : Bool}
    (h : HotB.op q a = some (w,b,y)) :
    5 ≤ q → physical (index q) a = some (w,b,index y) ∧ 5 ≤ y := by
  unfold HotB.op at h
  split at h
  · rename_i ht
    have z := compatible ⟨q,ht.1⟩ ⟨a,ht.2⟩
    simp [fits,h] at z
    intro A
    exact z.resolve_left (Nat.not_lt.mpr A)
  · contradiction

theorem lift {n : Nat} {c d : Cfg} (p : HotB.RightTime.Exact n c d)
    (hc : 5 ≤ c.q) : Reach physical n (transfer c) (transfer d) := by
  induction p with
  | refl => exact fun x => ⟨x,.refl _⟩
  | @cons a b c n e _ ih =>
    have mid : step physical (transfer a) = some (transfer b) ∧ 5 ≤ b.q := by
      unfold HotB.tick at e
      cases v : HotB.op a.q (a.r.headD 0) with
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

def validRow (q : Fin 33) (a : Fin 2) : Bool :=
  match physical q.val a.val with
  | none => decide (q.val = 32)
  | some (w,_,k) => decide (q.val < 32 ∧ w < 2 ∧ k ≤ 32 ∧
      (k = 32 ↔ q.val = 3 ∧ a.val = 1))

theorem checked : ∀ q a, validRow q a = true := by decide

theorem binary {n : Nat} {a b : Transfer33b.Board} (p : Walk physical n a b)
    (h : Binary a) (hq : a.q ≤ 32) : Binary b := by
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

def render (t : Table) (halt : Nat) : String :=
  let label := fun q =>
    if q = halt then 'Z' else "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefgh".toList.getD q '?'
  let action := fun q bit =>
    match t q bit with
    | none => "---"
    | some (w,right,y) =>
      String.mk ["01".toList.getD w '?', if right then 'R' else 'L', label y]
  String.intercalate "_" ((List.range halt).map fun q => action q 0 ++ action q 1)

#print axioms compatible
#print axioms checked
#print axioms lift
#print axioms binary
end Thirteen
