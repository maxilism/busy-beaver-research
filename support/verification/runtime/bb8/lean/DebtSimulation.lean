import DebtTable
namespace Activity
open Eight Eight.Q

def Guard (c : Cfg) := Record.guarded c ∧ Good c

theorem guard_step {c : Cfg} (h : Guard c) : Guard (step m3 c) :=
  ⟨Record.guards_step c h.1, next_good c h.2⟩

def aFee (c : Cfg) : Nat := if c.q = A then 1 else 0

def cost (c : Cfg) : Nat := Record.cost c + 2*aFee c

private theorem head_push (b : Bool) (r : List Bool) :
  (pushCell b r).headD false = b := by cases b <;> cases r <;> rfl
private theorem drop_push (b : Bool) (r : List Bool) :
  (pushCell b r).drop 1 = r := by cases b <;> cases r <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem one_sim {c : Cfg} (h : Guard c) : run machine (cost c) (embed c) = embed (step m3 c) := by
  rcases c with ⟨q,p,l,b,r⟩
  rcases h with ⟨hGuard,hGood⟩
  cases q <;> cases b <;> try rfl
  all_goals simp_all [Good,Record.guarded]
  all_goals try (obtain ⟨_,rfl⟩ := hGuard)
  all_goals try (have hl : ∃ w, l = true::w := by
                   cases l with
                   | nil => simp_all
                   | cons v w => cases v <;> simp_all
                 obtain ⟨w,rfl⟩ := hl)
  all_goals try (cases r <;> simp [cost,aFee,Record.cost,embed,run,step,m3,machine,exec,pushCell] <;> done)
  all_goals simp [cost,aFee,Record.cost,embed,run,step,m3,machine,exec,
    head_push,drop_push,pushCell,Int.add_sub_cancel,Int.sub_add_cancel]

/-- Native A invocations, not visits to the physical auxiliary detour states. -/
def aCalls : Nat → Cfg → Nat
  | 0,_ => 0
  | n+1,c => aFee c + aCalls n (step m3 c)

def elapsed (n : Nat) (c : Cfg) := RankClock.traceCost n c + 2*aCalls n c

theorem elapsed_succ (n : Nat) (c : Cfg) : elapsed (n+1) c = cost c + elapsed n (step m3 c) := by
  unfold elapsed cost
  rw [RankClock.traceCost,aCalls]; omega

theorem simulate (n : Nat) {c : Cfg} (h : Guard c) :
    run standard (elapsed n c) (relabel (embed c)) = relabel (embed (run m3 n c)) := by
  rw [rename_run]
  apply congrArg relabel
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [elapsed_succ,run_add,one_sim h,ih (guard_step h),run]

theorem from_boot (n : Nat) : run standard (4 + elapsed n Record.twoMarks) blank =
    relabel (embed (run m3 n Record.twoMarks)) := by
  rw [run_add,bootstrap]
  exact simulate n ⟨Record.marks_guarded, by simp [Good, Record.twoMarks]⟩

theorem guard_run (n : Nat) {c : Cfg} (h : Guard c) : Guard (run m3 n c) := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih (guard_step h)

#print axioms one_sim
#print axioms from_boot
end Activity
