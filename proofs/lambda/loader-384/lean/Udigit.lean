-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
set_option autoImplicit false
namespace BBZ.DOne.Udigit
section -- Times
variable {o c d r s M N : Nat}

/-- The counter at time s. -/
def tm (o s : Nat) : Nat := o^(o^s)
/-- Times that a run entered at time c can still produce. -/
def From (o c s : Nat) : Prop := ∃ q, s = c + q*o^c
def Later (o c N : Nat) : Prop := ∃ s, From o c s ∧ N = tm o s

theorem tm_zero : tm o 0 = o := by simp [tm]
theorem tm_pow (s r : Nat) : tm o s ^ tm o r = tm o (s + o^r) := by
  unfold tm; rw [← Nat.pow_mul,← Nat.pow_add]
theorem tm_lt (ho : 2 ≤ o) (h : r < s) : tm o r < tm o s :=
  Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) h)
theorem tm_inj (ho : 2 ≤ o) (e : tm o r = tm o s) : r = s := by
  rcases Nat.lt_trichotomy r s with h|h|h
  · have := tm_lt ho h; omega
  · exact h
  · have := tm_lt ho h; omega
theorem tm_two (ho : 2 ≤ o) (s : Nat) : 2 ≤ tm o s := by
  have p : 0 < o^s := Nat.pow_pos (by omega)
  have q : o^1 ≤ o^(o^s) := Nat.pow_le_pow_right (by omega) p
  rw [Nat.pow_one] at q; exact Nat.le_trans ho q

theorem From.refl (c : Nat) : From o c c := ⟨0,by simp⟩
theorem From.le (p : From o c s) : c ≤ s := by obtain ⟨q,rfl⟩ := p; omega
theorem From.mul (R : Nat) (p : From o c s) (q : From o c r) : From o c (s + R*o^r) := by
  obtain ⟨a,rfl⟩ := p; obtain ⟨b,rfl⟩ := q
  refine ⟨a + R*o^(b*o^c),?_⟩
  rw [Nat.pow_add,Nat.add_mul,Nat.mul_comm (o^c),← Nat.mul_assoc,Nat.add_assoc]
theorem From.add (p : From o c s) (q : From o c r) : From o c (s + o^r) := by
  have h := From.mul 1 p q
  rwa [Nat.one_mul] at h
theorem From.trans (p : From o c d) (q : From o d s) : From o c s := by
  obtain ⟨a,rfl⟩ := q; exact From.mul a p p

theorem Later.at (p : From o c s) : Later o c (tm o s) := ⟨s,p,rfl⟩
theorem Later.pow (p : Later o c M) (q : Later o c N) : Later o c (M^N) := by
  obtain ⟨a,x,rfl⟩ := p; obtain ⟨b,y,rfl⟩ := q
  exact ⟨_,x.add y,tm_pow a b⟩
theorem Later.trans (p : From o c d) (q : Later o d N) : Later o c N := by
  obtain ⟨s,x,rfl⟩ := q; exact ⟨s,p.trans x,rfl⟩

/-- Size of the table after d descents, and the two entry times at depth d. -/
def rk (d : Nat) : Nat := 2^d - 1
def cs (o : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => (cs o d + rk d*o^(cs o d)) + rk d*o^(cs o d + rk d*o^(cs o d))
def as (o d : Nat) : Nat := cs o d + rk d*o^(cs o d)
def bs (o K : Nat) : Nat := as o (K-1) + o^(as o (K-1))

theorem cs_succ (d : Nat) : cs o (d+1) = as o d + rk d*o^(as o d) := rfl
theorem rk_succ (d : Nat) : rk (d+1) = 2*rk d+1 := by
  have : 0 < 2^d := Nat.pow_pos (by decide)
  unfold rk; rw [Nat.pow_succ]; omega
theorem cs_as (d : Nat) : From o (cs o d) (as o d) := ⟨rk d,rfl⟩
theorem as_cs (d : Nat) : From o (as o d) (cs o (d+1)) := ⟨rk d,rfl⟩
theorem cs_from (h : c ≤ d) : From o (cs o c) (cs o d) := by
  induction h with
  | refl => exact From.refl _
  | step _ ih => exact ih.trans ((cs_as _).trans (as_cs _))
theorem as_mono (h : c ≤ d) : as o c ≤ as o d := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_trans (as_cs _).le (cs_as _).le)
theorem as_ge (ho : 2 ≤ o) (d : Nat) : d ≤ as o d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    cases d with
    | zero => simp [as,cs,rk]
    | succ d =>
      refine Nat.le_trans ?_ (cs_as (o:=o) (d+2)).le
      have p : 0 < o^(as o (d+1)) := Nat.pow_pos (by omega)
      have q : 1 ≤ rk (d+1) := by rw [rk_succ]; omega
      have := Nat.mul_le_mul q p
      rw [cs_succ]; omega
theorem as_zero : as o 0 = 0 := by simp [as,cs,rk]
theorem as_one : as o 1 = 1 := by simp [as,cs,rk]
theorem cs_two : cs o 2 = bs o 2 := by
  show as o 1 + rk 1*o^(as o 1) = as o 1 + o^(as o 1)
  rw [show rk 1 = 1 from rfl,Nat.one_mul]
end
end BBZ.DOne.Udigit
