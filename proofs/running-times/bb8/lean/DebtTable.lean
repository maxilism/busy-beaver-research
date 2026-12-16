import FirstClock

namespace Activity
open Eight Eight.Q

/-- Physical (native alphabet) table. The candidate starts in E. -/
def machine : Table
  | A,false => some ⟨true,false,H⟩  | A,true => some ⟨false,false,H⟩
  | H,false => some ⟨false,false,B⟩ | H,true => some ⟨true,true,G⟩
  | E,false => some ⟨false,true,F⟩
  | F,false => some ⟨true,false,A⟩
  | q,b => m3 q b

theorem physical_table : code machine [A,B,C,D,E,F,G,H] =
  "1LH0LH_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA1RZ_0LC1RB_0LB1RG" := by decide

/-- Exchange A,E so that the public table starts in the usual A. -/
def rename : Q → Q | A => E | E => A | q => q
def standard (q : Q) (b : Bool) :=
  (machine (rename q) b).map fun a => {a with dest := rename a.dest}
def relabel (c : Cfg) := {c with q := rename c.q}

theorem printed_table : code standard [A,B,C,D,E,F,G,H] =
  "0RF0RC_1LC1RE_1RA0LD_0RB0LG_1LH0LH_1LE1RZ_0LC1RB_0LB1RG" := by decide

theorem rename_step (c : Cfg) : step standard (relabel c) = relabel (step machine c) := by
  rcases c with ⟨q,p,l,b,r⟩; cases q <;> cases b <;> rfl

theorem rename_run (n : Nat) (c : Cfg) : run standard n (relabel c) = relabel (run machine n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [run,rename_step,ih,run]

/-- Tape encoding at native synchronization points: shift the whole trajectory right one,
    and remove the immediate left mark at F. The unredeemed debt in Z is two cells left. -/
def embed (c : Cfg) : Cfg := {c with pos := c.pos+1, left := match c.q with
  | F => pushCell false (c.left.drop 1)
  | Z => true :: pushCell false (c.left.drop 2)
  | _ => c.left }

theorem bootstrap : run standard 4 blank = relabel (embed Record.twoMarks) := rfl

end Activity
