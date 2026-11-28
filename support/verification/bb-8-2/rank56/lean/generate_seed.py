# Copyright 2026 maxilism
# SPDX-License-Identifier: CC-BY-4.0

"""Emit short, kernel-reducible blocks. A wrong checkpoint makes the corresponding Lean lemma fail."""
import sys
from literal import Tape,parse
STANDARD = "1LH1RZ_1LC1RF_1RE0LD_0RB0LG_1RA0RC_1RB0LC_0LC1RB_0LE0LB"

def bits(n):
    return "["+",".join("true" if n>>i&1 else "false" for i in range(n.bit_length()))+"]"

def cfg(t):
    b="true" if t.right&1 else "false"
    return f'⟨Q.{t.q}, {t.h}, {bits(t.left)}, {b}, {bits(t.right>>1)}⟩'

def generate(out):
    def emit(line):
        print(line,file=out)
    emit("""-- Copyright 2026 maxilism
-- SPDX-License-Identifier: CC-BY-4.0

import Record
namespace Seed56
open Eight
def exactSeed : Cfg :=
  ⟨Q.A,227,(RankSix.bits (Recursion.ranks (Recursion.units Recursion.edge 2) 56) 0).reverse,false,[]⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000""")
    table=parse(STANDARD)
    t=Tape()
    total=35243
    block=384
    offset=0
    emit("def c0 := blank")
    emit("theorem trace0 : run Record.standard 0 blank = c0 := rfl")
    while offset<total:
        step=min(block,total-offset)
        t.run(table,step)
        nxt=offset+step
        emit(f"def c{nxt} : Cfg := {cfg(t)}")
        emit(f"theorem block{nxt} : run Record.standard {step} c{offset} = c{nxt} := by decide")
        emit(f"theorem trace{nxt} : run Record.standard {nxt} blank = c{nxt} := by")
        emit(f"  change run Record.standard ({offset}+{step}) blank = _")
        emit(f"  rw [run_add,trace{offset},block{nxt}]")
        offset=nxt
    emit("theorem checked : run Record.standard 35243 blank = exactSeed := by")
    emit("  rw [trace35243]; decide")
    emit("""def sourceSeed : Cfg := {exactSeed with q := Q.F}
theorem source_guard : Record.guarded sourceSeed := by
  refine ⟨by decide, (fun h => by cases h), ?_⟩
  intro _
  exact ⟨sourceSeed.left.drop 2, by decide⟩
theorem from_seed (n : Nat) :
    ∃ t, run Record.standard (35243+t) blank = Record.relabel (run m3 n sourceSeed) := by
  obtain ⟨t,ht⟩ := Record.from_guard n sourceSeed source_guard
  refine ⟨t,?_⟩
  rw [run_add,checked]
  change run Record.standard t (Record.relabel sourceSeed) = _
  rw [Record.swap_run,ht]
#print axioms checked
#print axioms from_seed
end Seed56""")
if __name__=="__main__":
    generate(sys.stdout)
