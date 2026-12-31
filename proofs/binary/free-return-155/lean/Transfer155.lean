-- maxilism | CC BY 4.0 for original contributions
import Startup155
import Physical155
set_option autoImplicit false
set_option maxRecDepth 20000
namespace Writer155
open FreeReturn (rb bl Phys)
open BBZ.DOne.T397 (program)

/-- Binary numbers as streams of cells. -/
def cells (n : Nat) : FreeReturn.Str Bool := fun i => n.testBit i
def view (c : Cfg) : FreeReturn.Cfg := ⟨c.q,cells c.l,cells c.r⟩

theorem same_table : ∀ q, q < 155 → ∀ b : Bool, FreeReturn.act q b =
    (decide (act q b.toNat % 2 = 1),decide (act q b.toNat / 2 % 2 = 1),act q b.toNat / 4) := by
  have h : (List.range 155).all (fun q => [false,true].all fun b => decide (FreeReturn.act q b =
    (decide (act q b.toNat % 2 = 1),decide (act q b.toNat / 2 % 2 = 1),act q b.toNat / 4))) = true := by
    decide +kernel
  intro q hq b
  rw [List.all_eq_true] at h
  have k := h q (List.mem_range.mpr hq)
  rw [List.all_eq_true] at k
  exact of_decide_eq_true (k b (by cases b <;> simp))
theorem targets : ∀ q, q < 155 → ∀ b, b < 2 → act q b / 4 ≤ 155 := by
  have h : (List.range 155).all (fun q => (List.range 2).all fun b => decide (act q b / 4 ≤ 155)) = true := by
    decide +kernel
  intro q hq b hb
  rw [List.all_eq_true] at h
  have k := h q (List.mem_range.mpr hq)
  rw [List.all_eq_true] at k
  exact of_decide_eq_true (k b (List.mem_range.mpr hb))

theorem cells_cons (n w : Nat) (hw : w < 2) :
    FreeReturn.cons (decide (w = 1)) (cells n) = cells (2*n+w) := by
  funext i
  cases i with
  | zero => simp only [FreeReturn.cons,cells,Nat.testBit_zero]; congr 1; apply propext; omega
  | succ i => simp only [FreeReturn.cons,cells,Nat.testBit_succ]; congr 1; omega
theorem cells_tail (n : Nat) : FreeReturn.tail (cells n) = cells (n/2) := by
  funext i; simp only [FreeReturn.tail,cells,Nat.testBit_succ]
theorem cells_zero (n : Nat) : cells n 0 = decide (n % 2 = 1) := by simp only [cells,Nat.testBit_zero]

theorem view_step (c : Cfg) (h : c.q < 155) : FreeReturn.step (view c) = view (step c) := by
  obtain ⟨q,l,r⟩ := c
  have hb : (decide (r%2 = 1)).toNat = r%2 := by
    rcases Nat.mod_two_eq_zero_or_one r with e | e <;> simp [e]
  have t := same_table q h (decide (r%2 = 1))
  rw [hb] at t
  have n : q ≠ 155 := Nat.ne_of_lt h
  simp only [FreeReturn.step,view,cells_zero,t,step,ite_eq_right n]
  by_cases d : act q (r%2) / 2 % 2 = 1
  · simp only [d,decide_true,FreeReturn.go,ite_true,cells_cons _ _ (Nat.mod_lt _ (by decide : 0 < 2)),cells_tail]
  · simp only [d,decide_false,FreeReturn.go,ite_false,cells_zero,
      cells_cons _ _ (Nat.mod_lt _ (by decide : 0 < 2)),cells_tail]

theorem stays (n : Nat) (c : Cfg) (h : c.q = 155) : iter n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,step,ite_eq_left h,ih]
theorem step_le (c : Cfg) (h : c.q < 155) : (step c).q ≤ 155 := by
  have k := targets c.q h (c.r%2) (Nat.mod_lt _ (by decide))
  simp only [step,ite_eq_right (Nat.ne_of_lt h)]
  split <;> exact k
theorem transfer (n : Nat) : ∀ c : Cfg, c.q ≤ 155 → (iter n c).q ≠ 155 →
    FreeReturn.Runs n (view c) (view (iter n c)) := by
  induction n with
  | zero => intro c _ _; exact .nil _
  | succ n ih =>
    intro c h k
    have hc : c.q ≠ 155 := fun e => k (by rw [stays _ c e]; exact e)
    have lt : c.q < 155 := by omega
    refine .cons hc ?_
    rw [view_step c lt]
    exact ih (step c) (step_le c lt) k

theorem cells_code (w : W) : cells (code w) = FreeReturn.cr (rb w bl) := by
  induction w with
  | nil =>
    have k : ∀ i, FreeReturn.cr bl i = false := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        rcases i with _ | _ | i
        · rfl
        · rfl
        · exact ih i (by omega)
    funext i; simp only [code,cells,Nat.zero_testBit]; exact (k i).symm
  | cons b w ih =>
    cases b with
    | true =>
      rw [rb,FreeReturn.cr_cons,← ih,code]
      have a := cells_cons (code w) 0 (by decide)
      have b := cells_cons (2*code w+0) 1 (by decide)
      rw [show 1+4*code w = 2*(2*code w+0)+1 by omega,← b,← a]; rfl
    | false =>
      rw [rb,FreeReturn.cr_cons,← ih,code]
      have a := cells_cons (code w) 1 (by decide)
      have b := cells_cons (2*code w+1) 1 (by decide)
      rw [show 3+4*code w = 2*(2*code w+1)+1 by omega,← b,← a]; rfl
theorem cells_blank : cells 0 = FreeReturn.cl bl := by
  have k : ∀ i, FreeReturn.cl bl i = false := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rcases i with _ | _ | i
      · rfl
      · rfl
      · exact ih i (by omega)
  funext i; simp only [cells,Nat.zero_testBit]; exact (k i).symm
theorem view_entry (w : W) : view ⟨104,0,code w⟩ = FreeReturn.D w := by
  simp only [view,cells_blank,cells_code]; rfl

/-- The blank tape in the start state. -/
def start : FreeReturn.Cfg := ⟨0,fun _ => false,fun _ => false⟩
theorem view_blank : view blank = start := by
  simp only [view,blank,start]
  have k : cells 0 = fun _ => false := by funext i; exact Nat.zero_testBit i
  rw [k]

/-- State 0, head at 0, all cells 0. -/
def origin : Phys := ⟨0,0,fun _ => false⟩
theorem origin_view : origin.view = start := rfl
theorem same_word : FreeReturn.start program = term program ++ [false] := by decide +kernel

end Writer155
#print axioms Writer155.same_table
#print axioms Writer155.same_word
#print axioms Writer155.transfer
