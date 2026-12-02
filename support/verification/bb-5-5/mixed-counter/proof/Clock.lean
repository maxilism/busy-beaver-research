/-
  A majorant for padded elapsed time of the comparator U0.
  The paper derives `Schedule` from the table: each primitive input
  has at most as many nonzero cells as there have been transitions.
  This module bounds the elapsed time under that schedule.
-/
import Growth
namespace Clock
open BB55Growth (it it_head it_add succF ff fw fw2 fw3)

structure Good (g : Nat → Nat) : Prop where
  infl : ∀ x, x ≤ g x
  grow : ∀ x, 1 ≤ x → x < g x
  strict : ∀ {x y}, x < y → g x < g y

theorem mono (p : Good g) (h : x ≤ y) : g x ≤ g y := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · simp [h]
  · exact Nat.le_of_lt (p.strict h)

theorem more (p : Good g) (h : k ≤ j) : it g k x ≤ it g j x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (p.infl _)

theorem istrict (p : Good g) (k : Nat) (h : x < y) : it g k x < it g k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact p.strict ih

theorem imono (p : Good g) (k : Nat) (h : x ≤ y) : it g k x ≤ it g k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact mono (g:=g) p ih

theorem up_two (g : Nat → Nat) : succF g 2 = g (g 2) := rfl

theorem at_two (hg : Good g) (h : x < g 2) : g x < succF g 2 := hg.strict h

theorem gup (p : Good g) : Good (succF g) := by
  constructor
  · intro x; exact more (k:=0) p (Nat.zero_le x)
  · intro x hx; exact Nat.lt_of_lt_of_le (p.grow x hx) (more (k:=1) p hx)
  · intro x y h; exact Nat.lt_of_lt_of_le (istrict p x h) (more p (Nat.le_of_lt h))

theorem gf (k : Nat) : Good (ff k) := by
  induction k with
  | zero => exact ⟨fun _ => Nat.le_succ _, fun _ _ => Nat.lt_succ_self _, fun h => Nat.succ_lt_succ h⟩
  | succ k ih => exact gup ih

theorem rank (hx : 1 ≤ x) (h : i ≤ j) : ff i x ≤ ff j x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (more (k:=1) (gf _) hx)

theorem gd : Good fw := by
  constructor
  · intro x; exact (gf x).infl x
  · intro x; exact (gf x).grow x
  · intro x y h
    exact Nat.lt_of_lt_of_le ((gf x).strict h) (rank (by omega : 1 ≤ y) (Nat.le_of_lt h))

theorem f0it (k x : Nat) : it (ff 0) k x = x + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [it, ff] at *; omega

theorem f1eq (x : Nat) : ff 1 x = 2*x := by
  change it (ff 0) x x = _; rw [f0it]; omega

theorem f1it (k x : Nat) : it (ff 1) k x = 2^k*x := by
  induction k with
  | zero => simp [it]
  | succ k ih => simp [it, f1eq, ih, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

theorem f2eq (x : Nat) : ff 2 x = 2^x*x := f1it x x

-- A loose common primitive cost envelope. On inputs to all of U0's
-- rules, r+n is bounded by elapsed unpadded blank-run time.
def envelope (r n : Nat) := 2*r*n + 14*(r+n) + 74

def c1 (r n : Nat) := if r=1 then 2*n+5 else 2*r*n+12*r-8
def c2 (r n : Nat) := if r=2 then 14*n+45 else (2*r+8)*n+12*r+16
def c3 (r n : Nat) := (2*r+2)*n+12*r+39
def c4 (r n : Nat) := (2*r+4)*n+14*r+74
def c5 (r n : Nat) := if r=2 then 11*n+54 else (2*r+5)*n+9*r+28

theorem ec1 (r n : Nat) : c1 r n ≤ envelope r n := by
  dsimp [c1, envelope]; split <;> omega

theorem ec2 (r n : Nat) : c2 r n ≤ envelope r n := by
  dsimp [c2, envelope]; split <;> simp [Nat.add_mul] <;> omega

theorem ec3 (r n : Nat) : c3 r n ≤ envelope r n := by
  simp [c3, envelope, Nat.add_mul]; omega

theorem ec4 (r n : Nat) : c4 r n ≤ envelope r n := by
  simp [c4, envelope, Nat.add_mul]; omega

theorem ec5 (r n : Nat) : c5 r n ≤ envelope r n := by
  dsimp [c5, envelope]; split <;> simp [Nat.add_mul] <;> omega

theorem expPad (t : Nat) (h : 100 ≤ t) : 2*t + 89 ≤ 2^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => decide
  | succ k ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem prim_bound (hc : c ≤ envelope r n) (h : r+n+100 ≤ t) : t+c ≤ ff 2 t := by
  have hrn : r+n ≤ t := by omega
  have h1 : 2*r*n ≤ 2*t*t := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  have h2 := Nat.mul_le_mul_left 14 hrn
  have h3 := Nat.mul_le_mul_right 74 (show 1 ≤ t by omega)
  have h4 := Nat.mul_le_mul_right t (expPad t (by omega))
  simp [envelope] at hc
  rw [Nat.add_mul] at h4; rw [f2eq]; omega

-- A list of k successive operations, written in clock order.
inductive Steps (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | nil : Steps R 0 t t
  | snoc : Steps R k t v → R v u → Steps R (k+1) t u

theorem seq_bound (p : Good g) (h : ∀ {t u}, R t u → u ≤ g t)
    (s : Steps R k t u) : u ≤ it g k t := by
  induction s with
  | nil => exact Nat.le_refl _
  | snoc _ z ih => exact Nat.le_trans (h z) (mono p ih)

-- These abstractions throw away output counter values, but preserve
-- the input rank, the available space and the maximum number of calls.
-- Every valid schedule of the actual machine embeds, not vice versa.
def one : Nat → Nat → Nat → Prop
  | 0, _, _ => False
  | r+1, t, u => ∃ n, r+1+n+100 ≤ t ∧
      if r=0 then u=t+c1 1 n else Steps (one r) (n+2) (t+c1 (r+1) n) u

theorem one_pad (z : one r t u) : r+100 ≤ t := by
  cases r with
  | zero => contradiction
  | succ r => obtain ⟨_, h, _⟩ := z; omega

theorem one_bound (z : one r t u) : u ≤ ff (r+1) t := by
  induction r generalizing t u with
  | zero => contradiction
  | succ r ih =>
    obtain ⟨n,h,s⟩ := z
    split at s
    · rename_i hr; subst r; subst u; exact prim_bound (ec1 1 n) h
    · have pp : t+c1 (r+1) n ≤ ff (r+1) t :=
        Nat.le_trans (prim_bound (ec1 _ _) h) (rank (by omega) (by omega))
      calc
        u ≤ it (ff (r+1)) (n+2) (t+c1 (r+1) n) := seq_bound (gf _) (fun h => ih h) s
        _ ≤ it (ff (r+1)) (n+2) (ff (r+1) t) := imono (gf _) _ pp
        _ = it (ff (r+1)) (n+3) t := it_head _ _ _
        _ ≤ it (ff (r+1)) t t := more (gf _) (by omega)

theorem one_diag (z : one r t u) : u ≤ fw t :=
  Nat.le_trans (one_bound z) (rank (by have := one_pad z; omega) (by have := one_pad z; omega))

def two (t u : Nat) : Prop := ∃ r n, 2≤r ∧ r+n+100 ≤ t ∧
  Steps (one (n+r+1)) (1+(if r=2 then 1 else 0)) (t+c2 r n) u

theorem two_bound (z : two t u) : u ≤ fw t := by
  obtain ⟨r,n,_,hp,s⟩ := z
  let b := n+r+2
  have hstart : t+c2 r n ≤ ff b t :=
    Nat.le_trans (prim_bound (ec2 _ _) hp) (rank (by omega) (by dsimp [b]; omega))
  have hk : 1+(if r=2 then 1 else 0) ≤ 2 := by split <;> decide
  calc
    u ≤ it (ff b) (1+(if r=2 then 1 else 0)) (t+c2 r n) :=
      seq_bound (gf _) (fun a => one_bound a) s
    _ ≤ it (ff b) 2 (t+c2 r n) := more (gf _) hk
    _ ≤ it (ff b) 2 (ff b t) := imono (gf _) 2 hstart
    _ = it (ff b) 3 t := rfl
    _ ≤ ff (b+1) t := more (gf _) (by omega)
    _ ≤ fw t := rank (by omega) (by dsimp [b]; omega)

inductive Low : Nat → Nat → Prop where
  | primitive {r n c t : Nat} : c ≤ envelope r n → r+n+100 ≤ t → Low t (t+c)
  | tierOne {r t u : Nat} : one r t u → Low t u
  | tierTwo {t u : Nat} : two t u → Low t u

theorem low_bound (s : Low t u) : u ≤ fw t := by
  cases s with
  | primitive hc hp => exact Nat.le_trans (prim_bound hc hp) (rank (by omega) (by omega))
  | tierOne z => exact one_diag z
  | tierTwo z => exact two_bound z

-- A three uses L3 + two tier ones + (r+n+1) tier twos. Only the
-- very last three may absorb a final L5 primitive. The inequality
-- deliberately over-approximates both cases.
def three (t u : Nat) : Prop := ∃ r n k, r+n+100 ≤ t ∧ k ≤ r+n+5 ∧ Steps Low k t u

theorem three_bound (z : three t u) : u ≤ succF fw t := by
  obtain ⟨r,n,k,hp,hk,s⟩ := z
  exact Nat.le_trans (seq_bound gd low_bound s) (more gd (by omega))

theorem diag2 : fw 2 = 8 := rfl

theorem head767 : 767 ≤ succF fw 2 := by
  have h8 : 767 ≤ ff 2 8 := by rw [f2eq]; decide
  have hr := rank (x:=8) (i:=2) (j:=8) (by decide) (by decide)
  have hz : 767 ≤ fw 8 := Nat.le_trans h8 hr
  have e : succF fw 2 = fw 8 := Eq.trans (up_two fw) (congrArg fw diag2)
  exact e.symm ▸ hz

-- From the step-667 checkpoint, two rank-22 evaluations produce
-- N2 = F_22^2(1) in unary. Five low-tier operations follow (L4, two
-- rank-2 ones and two twos), then N2+24 threes including the last L5.
structure Schedule (N2 S : Nat) : Prop where
  bootLarge : 767 ≤ N2+25
  clocks : ∃ a b, Steps (one 22) 2 767 a ∧ N2+100 ≤ a ∧
    Steps Low 5 a b ∧ Steps three (N2+24) b (S+100)

/-- Let B=succF(succF(fw))=f_(ω+2). Any schedule of the comparator's shape
    satisfies S+100 ≤ B(N2+25) < B(B(2)) = f_(ω+3)(2). -/
theorem actual_upper (s : Schedule N2 S) :
    S+100 ≤ fw2 (N2+25) ∧ fw2 (N2+25) < fw3 2 := by
  obtain ⟨a,b,s22,space,sp,s3⟩ := s.clocks
  have ha := seq_bound gd (fun h => one_diag (r:=22) h) s22
  have hb := seq_bound gd low_bound sp
  have hc := seq_bound (gup gd) three_bound s3
  let X := N2+25
  have hX : 767 ≤ X := s.bootLarge
  have pre : b ≤ succF fw X := calc
    b ≤ it fw 5 a := hb
    _ ≤ it fw 5 (it fw 2 767) := imono gd _ ha
    _ = it fw 7 767 := (it_add fw 2 5 767).symm
    _ ≤ it fw 7 X := imono gd _ hX
    _ ≤ succF fw X := more gd (by omega)
  constructor
  · calc
      S+100 ≤ it (succF fw) (N2+24) b := hc
      _ ≤ it (succF fw) (N2+24) (succF fw X) := imono (gup gd) _ pre
      _ = it (succF fw) (N2+25) X := it_head _ _ _
  · have bound' : X < succF fw (succF fw 2) := calc
      X < a := by dsimp [X]; omega
      _ ≤ it fw 2 767 := ha
      _ ≤ it fw 2 (succF fw 2) := imono gd _ head767
      _ ≤ succF fw (succF fw 2) := more gd (by have := head767; omega)
    have bound : X < succF (succF fw) 2 := (up_two (succF fw)).symm ▸ bound'
    exact at_two (x:=X) (gup (gup gd)) bound

#print axioms actual_upper
end Clock
