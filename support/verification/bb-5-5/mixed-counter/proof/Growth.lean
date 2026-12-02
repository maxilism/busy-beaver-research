/- BB(5,5): arithmetic of the evaluated macro system.
   Lean 4.36.0; no Mathlib or other external dependency. -/
import Std

namespace BB55Growth

/-- `it g k x` applies `g` exactly `k` times to `x`. -/
def it {α : Type} (g : α → α) : Nat → α → α
  | 0, x => x
  | k+1, x => g (it g k x)

theorem it_add {α} (g : α → α) (k l : Nat) (x : α) :
    it g (k+l) x = it g l (it g k x) := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg g ih

theorem it_head {α} (g : α → α) (n : Nat) (x : α) : it g n (g x) = it g (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih

private theorem advance {α} (g : α → α) (v : α → Nat) (d : Nat)
    (step : ∀ x, v x + d ≤ v (g x)) (k : Nat) (x : α) :
    v x + k*d ≤ v (it g k x) := by
  induction k with
  | zero => simp [it]
  | succ k ih =>
    have h := step (it g k x)
    simp only [it, Nat.succ_mul]
    omega

private theorem sim {α} (g : α → α) (v : α → Nat) (w : Nat → Nat)
    (step : ∀ x n, 2*n ≤ v x → 2*w n < v (g x))
    (k : Nat) (x : α) (n : Nat) (hx : 2*n < v x) :
    2*it w k n < v (it g k x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact step _ _ (Nat.le_of_lt ih)

/-- `ff k` is finite `f_k`, including `f_0`. -/
def ff : Nat → Nat → Nat
  | 0, n => n+1
  | k+1, n => it (ff k) n n

def fw (n : Nat) := ff n n
/-- A successor on the hierarchy, e.g. `succF fw = f_(ω+1)`. -/
def succF (g : Nat → Nat) (n : Nat) := it g n n

def fw1 := succF fw
def fw2 := succF fw1
def fw3 := succF fw2

/-- `F k` is paper `F_(k+1)`, so no dummy rank zero is needed. -/
def F : Nat → Nat → Nat
  | 0, x => x+2
  | k+1, x => it (F k) (x+2) 1

theorem F_gain (k x : Nat) : x+2 ≤ F k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := advance (F k) id 2 ih (x+2) 1
    change 1+(x+2)*2 ≤ it (F k) (x+2) 1 at this
    change x+2 ≤ it (F k) (x+2) 1
    omega

theorem F_mono (k : Nat) {x y : Nat} (h : x ≤ y) : F k x ≤ F k y := by
  cases k with
  | zero => exact Nat.add_le_add_right h 2
  | succ k =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    change it (F k) (x+2) 1 ≤ it (F k) (x+d+2) 1
    rw [show x+d+2 = (x+2)+d by omega, it_add _ (x+2) d]
    have := advance (F k) id 2 (F_gain k) d (it (F k) (x+2) 1)
    simp only [id_eq] at this
    omega

private theorem F_dom_succ (k n : Nat) (ih : ∀ t, 2*ff k t ≤ F k (2*t)) :
    2*ff (k+1) n < F (k+1) (2*n) := by
  have hs (j : Nat) : 2*it (ff k) j n ≤ it (F k) j (it (F k) n 1) := by
    induction j with
    | zero =>
      have := advance (F k) id 2 (F_gain k) n 1
      simp only [id_eq] at this
      simp only [it]; omega
    | succ j ihj =>
      exact Nat.le_trans (ih _) (F_mono k ihj)
  have h := hs n
  have h' := advance (F k) id 2 (F_gain k) 2 (it (F k) n (it (F k) n 1))
  simp only [id_eq] at h'
  change 2*it (ff k) n n < it (F k) (2*n+2) 1
  rw [it_add, show 2*n = n+n by omega, it_add]
  omega

/-- One uniform induction instead of separate low-rank closed forms. -/
theorem F_dom (k n : Nat) : 2*ff k n ≤ F k (2*n) := by
  induction k generalizing n with
  | zero => simp [ff, F]; omega
  | succ k ih => exact Nat.le_of_lt (F_dom_succ k n ih)

theorem F_dom_strict (k n : Nat) : 2*ff (k+1) n < F (k+1) (2*n) :=
  F_dom_succ k n (F_dom k)

private theorem F_rank_step (k : Nat) : F k 1 + 4 ≤ F (k+1) 1 := by
  change F k 1 + 4 ≤ F k (F k (F k 1))
  have := F_gain k (F k 1)
  have := F_gain k (F k (F k 1))
  omega

theorem F_rank_gain (k : Nat) : 2*k+3 ≤ F k 1 := by
  induction k with
  | zero => decide
  | succ k ih => have := F_rank_step k; omega

private theorem F_rank_mono {a b : Nat} (h : a ≤ b) : F a 1 ≤ F b 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    have := F_rank_step (a+d); omega

/-- An ordinary pair `(a,N)` represents physical rank `r = a+2` and `N` ones. -/
abbrev St := Nat × Nat

def val (p : St) := p.2
/-- Next physical rank `s=N+r+1`; thus its index for `F` is `N+a+2`. -/
def T (p : St) : St :=
  let k := val p + p.1 + 2
  let u := F k 1
  (val p + p.1 + 1, if p.1 = 0 then F k u else u)

private theorem T_ge (p : St) : F (val p + p.1 + 2) 1 ≤ val (T p) := by
  simp only [val, T]
  split
  · have := F_gain (p.2+p.1+2) (F (p.2+p.1+2) 1); omega
  · exact Nat.le_refl _

theorem T_gain (p : St) : val p + 2 ≤ val (T p) := by
  have := T_ge p
  have := F_rank_gain (val p+p.1+2)
  omega

theorem T_dom (p : St) (n : Nat) (h : 2*n ≤ val p) :
    2*fw n < val (T p) := by
  have h1 := F_dom n n
  have h2 := F_mono n (x:=2*n) (y:=F n 1) (by have := F_rank_gain n; omega)
  have h3 := F_gain n (F n (F n 1))
  have h4 := F_rank_mono (a:=n+1) (b:=val p+p.1+2) (by omega)
  change F n (F n (F n 1)) ≤ _ at h4
  have h5 := T_ge p
  change 2*ff n n < _
  omega

/-- The standard reset 0 11 22 1 becomes rank 2 with 19 ones. -/
def seed : St := (0, 19)
theorem seed_ones : it (F 1) 2 1 = val seed := rfl

def block (m : Nat) : St := it T m seed
def G (m : Nat) := val (block m)

theorem G_gain (m : Nat) : 19 + 2*m ≤ G m := by
  have h := advance T val 2 T_gain m seed
  change 19+m*2 ≤ G m at h; omega

theorem G_mono {a b : Nat} (h : a ≤ b) : G a ≤ G b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  change G a ≤ val (it T (a+d) seed)
  rw [it_add]
  have h := advance T val 2 T_gain d (block a)
  change G a + d*2 ≤ val (it T d (it T a seed)) at h
  omega

theorem G_dom (m : Nat) : 2*fw1 m < G (2*m) := by
  have h := sim T val fw T_dom m (block m) m (by have := G_gain m; change 2*m < G m; omega)
  change 2*it fw m m < val (it T (2*m) seed)
  rw [show 2*m = m+m by omega, it_add]; exact h

/-- Ordinary rank-at-least-two L3 followed by full evaluation of its twos. -/
def V (p : St) := block (val p + p.1 + 3)
theorem V_gain (p : St) : val p + 2 ≤ val (V p) := by
  change val p + 2 ≤ G (val p+p.1+3)
  have := G_gain (val p+p.1+3); omega

theorem V_dom (p : St) (m : Nat) (h : 2*m ≤ val p) :
    2*fw1 m < val (V p) := by
  apply Nat.lt_of_lt_of_le (G_dom m)
  exact G_mono (by omega : 2*m ≤ val p+p.1+3)

/- Mixed boot: 4 2 3 2^4, evaluated from the right. -/
def smallH := fw1 2
def X := fw2 2
private theorem succ_two (g : Nat → Nat) : succF g 2 = g (g 2) := rfl
private theorem fw_two : fw 2 = 8 := rfl
private theorem smallH_eq : smallH = fw 8 := by rw [smallH, fw1, succ_two, fw_two]
private theorem X_eq : X = fw1 smallH := by rw [X, fw2, succ_two, smallH]
private theorem target_eq : fw3 2 = fw2 X := by rw [fw3, succ_two, X]

/-- The pending 3 and then the pending single 2, after the four inner twos. -/
def preKick := T (V (block 4))
/-- Emitted threes minus one: the first three has a special rank-one rule. -/
def countFrom (p : St) := val p + p.1 + 2
private theorem count_ge (p : St) : val p ≤ countFrom p := by unfold countFrom; omega
abbrev ordinaryCount := countFrom preKick
/-- Rank-one L1 and first L3 produce the standard block with four twos. -/
def finalPair := it V ordinaryCount (block 4)

theorem boot_margin : 2*X ≤ ordinaryCount := by
  have h := T_dom seed 8 (by decide)
  change 2*fw 8 < G 1 at h
  rw [← smallH_eq] at h
  have h4 := G_mono (a:=1) (b:=4) (by decide)
  have hb := V_dom (block 4) smallH (by change 2*smallH ≤ G 4; omega)
  rw [← X_eq] at hb
  have ht := T_gain (V (block 4))
  change val (V (block 4)) + 2 ≤ val preKick at ht
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_of_lt hb)
    (Nat.le_add_right (val (V (block 4))) 2)) ht) (count_ge preKick)

/-- For any starting pair with at least one one, two groups of m ordinary
    threes prepare a doubled input and then simulate m hierarchy iterations. -/
theorem many_threes (p : St) (m k : Nat) (hp : 0 < val p) (hk : 2*m ≤ k) :
    2*fw2 m < val (it V k p) := by
  have h1 := advance V val 2 V_gain m p
  have h2 := sim V val fw1 V_dom m (it V m p) m (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [it_add V (2*m) d, show 2*m = m+m by omega, it_add V m m]
  have h3 := advance V val 2 V_gain d (it V m (it V m p))
  change 2*it fw1 m m < _
  omega

theorem final_ones : 2*fw3 2 < val finalPair := by
  rw [target_eq, finalPair]
  apply many_threes (block 4) X ordinaryCount _ boot_margin
  change 0 < G 4
  have := G_gain 4; omega

/-- L5 with physical rank `p.1+2` gives `N+r+4+[r=2]` nonzero cells. -/
def productivity (p : St) := val p + (p.1 + 2) + 4 + (if p.1 = 0 then 1 else 0)

theorem final_bound : 2*fw3 2 < productivity finalPair := by
  have hg (p : St) : val p ≤ productivity p := by unfold productivity; omega
  exact Nat.lt_of_lt_of_le final_ones (hg finalPair)

end BB55Growth
