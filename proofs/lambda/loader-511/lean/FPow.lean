-- maxilism | CC BY 4.0
import FMono

/-! Powers of 3. The 511-bit term starts from 3, so every counter, birth and tag of a run is a power of 3 (`Done.pow3`,
    `Pow3T`). The scan of its lookup uses two facts about them: two different powers of 3 differ by a factor of at
    least 3, and the level numerals are odd.
    The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Free
noncomputable section

def Pow3 (n : Nat) : Prop := ∃ i, n = 3^i
/-- f sends powers of 3 to powers of 3. -/
def Pres (f : Nat → Nat) : Prop := ∀ n, Pow3 n → Pow3 (f n)

theorem pow3_three : Pow3 3 := ⟨1,rfl⟩
theorem pow3_mul {a b : Nat} (ha : Pow3 a) (hb : Pow3 b) : Pow3 (a*b) := by
  obtain ⟨i,rfl⟩ := ha; obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j,(Nat.pow_add 3 i j).symm⟩
theorem pow3_pow {a : Nat} (ha : Pow3 a) (b : Nat) : Pow3 (a^b) := by
  obtain ⟨i,rfl⟩ := ha
  exact ⟨i*b,(Nat.pow_mul 3 i b).symm⟩
theorem pow3_pos {a : Nat} (ha : Pow3 a) : 1 ≤ a := by
  obtain ⟨i,rfl⟩ := ha
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega
theorem pow3_odd {a : Nat} (ha : Pow3 a) : a % 2 = 1 := by
  obtain ⟨i,rfl⟩ := ha
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega
/-- Of two powers of 3, the larger is more than twice the smaller. -/
theorem pow3_gap {x y : Nat} (hx : Pow3 x) (hy : Pow3 y) (lt : y < x) : y + y < x := by
  obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy
  have ij : j < i := by
    refine Nat.lt_of_not_le fun c => ?_
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) c))
  have h3 : 3^(j+1) ≤ 3^i := Nat.pow_le_pow_right (by decide) ij
  rw [Nat.pow_succ] at h3
  have := pow3_pos ⟨j,rfl⟩
  omega

/-! ### Counters -/
/-- A run that starts at a power of 3 returns a power of 3: every counter is the input,
    m^m, or the value of a call. -/
theorem Done.pow3 {T : Task} {y : Nat} (d : Done lean3 T y) : Pow3 (least T) → Pow3 y := by
  induction d with
  | stop => exact id
  | @main W m k r y _ _ a b => exact fun g => b (a (pow3_pow g m))
  | outerNil => exact id
  | outerCons _ _ a b => exact fun g => b (a g)
  | innerNil => exact id
  | skip _ _ a => exact a
  | @call W m r t ts x y _ _ _ _ a b => exact fun g => b (a (pow3_pow g m))

theorem val_pow3 {o : Nat} (lo : 2 ≤ o) (go : Pow3 o) (h : Nat) : Pow3 (val o h) :=
  Done.pow3 (val_runs lo h) go

/-- The chain of the 511-bit term: 3, D 3, D (D 3), ... -/
theorem iter3 (j : Nat) : 2 ≤ iter D 3 j ∧ Pow3 (iter D 3 j) := by
  induction j with
  | zero => exact ⟨by decide,pow3_three⟩
  | succ j ih => exact ⟨Nat.le_trans ih.1 (D_up ih.1),Done.pow3 (D_runs ih.1) ih.2⟩
theorem iter3_step (j : Nat) : B (iter D 3 j) ≤ iter D 3 (j+1) := D_ge (iter3 j).1

/-! ### Tables -/
/-- Every row, at every depth, has a power of 3 as birth and a map that keeps powers of 3. -/
inductive Pow3T : JT → Prop where
  | intro {U : JT} : (∀ q, q ∈ U → Pow3 q.birth ∧ Pres q.f) → (∀ q, q ∈ U → Pow3T q.src) → Pow3T U
variable {W : JT} {r t : J} {m : Nat}
theorem Pow3T.here (a : Pow3T W) (h : r ∈ W) : Pow3 r.birth ∧ Pres r.f := by
  cases a with | intro x _ => exact x _ h
theorem Pow3T.sub (a : Pow3T W) (h : r ∈ W) : Pow3T r.src := by
  cases a with | intro _ x => exact x _ h
theorem Pow3T.tag (a : Pow3T W) (h : r ∈ W) : Pow3 r.tag := (a.here h).2 _ (a.here h).1
theorem Pow3T.nil : Pow3T [] := .intro (fun _ h => nomatch h) (fun _ h => nomatch h)
theorem Pow3T.add (a : Pow3T W) (gm : Pow3 m) (k : Nat) : Pow3T (addJ W m k) := by
  constructor
  · intro q h
    rcases List.mem_append.mp h with h|h
    · exact a.here h
    · cases List.mem_singleton.mp h; exact ⟨gm,fun _ g => g⟩
  · intro q h
    rcases List.mem_append.mp h with h|h
    · exact a.sub h
    · cases List.mem_singleton.mp h; exact a

theorem probe_pow3 {x : Nat} : ∀ (V : JT) (a : Nat), (∀ q ∈ V, Pow3 q.tag) → Pow3 a →
    Pow3 (V.foldl (probe r t x) a)
  | [], _, _, ga => ga
  | q :: V, a, hq, ga => by
    rw [List.foldl_cons]
    refine probe_pow3 V _ (fun q' h => hq q' (.tail _ h)) ?_
    unfold probe; split
    · exact hq q (.head _)
    · exact ga

/-- The lookup keeps powers of 3: it returns its input, m times its input, or a saved tag. -/
theorem transport_pres (gm : Pow3 m) (hq : ∀ q ∈ r.src, Pow3 q.tag) :
    Pres (transport lean3 r t m) := by
  intro x gx
  unfold transport
  apply probe_pow3 _ _ hq
  split
  · exact gx
  · exact pow3_mul gm gx

theorem Pow3T.copy (a : Pow3T W) (hr : r ∈ W) (gm : Pow3 m) : Pow3T (copyJ lean3 W r t m) := by
  have v := a.sub hr
  have pt := transport_pres (t:=t) gm (fun q h => v.tag h)
  constructor
  · intro q h
    rcases List.mem_append.mp h with h|h
    · exact v.here h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact ⟨(a.here hp).1,fun n g => pt _ ((a.here hp).2 n g)⟩
  · intro q h
    rcases List.mem_append.mp h with h|h
    · exact v.sub h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      show Pow3T p.src
      exact a.sub hp
end
end BBZ.Free
