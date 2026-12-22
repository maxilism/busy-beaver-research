-- maxilism | CC BY 4.0
import LPc
import RecC
import FAll

/-! Loader's number is smaller than x 12 on every chain with x 1 = 256 that climbs by `B`, the bound function of the
    loop-free counter. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Loader BBZ.Free

/-- From a derivation to a bound for the reductions, one step of the chain further. -/
theorem Bd.climb {x : Nat → Nat} (step : ∀ j, B (x j) ≤ x (j+1)) {j k k' : Nat} {r : Tm} (p : Bd k' r) (l : k' ≤ k) (h : 2^(4*k+40) ≤ x j) :
    ∃ m, Len r m ∧ fgh 7 (max m (x j)) ≤ x (j+1) := by
  obtain ⟨K,P,d,e,t⟩ := p.tree
  have e' : threshold K P d ≤ x j := Nat.le_trans e (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h)
  obtain ⟨w,a,m,b,c⟩ := chain_size t x step j e'
  exact ⟨m,b,Nat.le_trans c a⟩
/-- A largest element. -/
theorem top {p : Nat → Prop} {b : Nat} (h0 : ∃ m, p m) (h : ∀ m, p m → m ≤ b) : ∃ M, p M ∧ ∀ m, p m → m ≤ M := by
  induction b with
  | zero => obtain ⟨m,q⟩ := h0; exact ⟨m,q,fun m' q' => by have := h m' q'; omega⟩
  | succ b ih =>
    by_cases c : p (b+1)
    · exact ⟨_,c,h⟩
    · exact ih fun m q => by
        have := h m q
        rcases Nat.lt_or_ge m (b+1) with l|l
        · omega
        · exact absurd (Nat.le_antisymm this l ▸ q) c

/-- x j has passed f₆(N), and N bounds what the program has computed so far. -/
def Past (x : Nat → Nat) (j N : Nat) : Prop := 99 ≤ N ∧ fgh 6 N ≤ x j

/-- The index at which all trees for one call of Derive may be used is reached in one step. -/
theorem reach {x : Nat → Nat} (step : ∀ j, B (x j) ≤ x (j+1)) {j N : Nat} (q : Past x j N) : 2^(4*Φ (5^(N+1))+40) ≤ x (j+1) := by
  obtain ⟨hN,q⟩ := q
  let c := 5^(N+1)
  have p5 : 1 ≤ 5^N := Nat.one_le_pow _ _ (by decide)
  have pw : ∀ a : Nat, 5^a ≤ 2^(3*a) := fun a => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  -- c + 100 and the level 2^(c+100) + 3 are far below f₆(N)
  have a1 : 3*(N+1) + 7 ≤ fgh 2 N := by
    rw [fgh_2]
    have : 8 ≤ 2^N := Nat.le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))
    have := Nat.mul_le_mul_right N this; omega
  have a2 : c+107 ≤ fgh 2 (fgh 2 N) := by
    have b := Nat.pow_le_pow_right (show 0 < 2 by decide) a1
    have b1 : 2^(3*(N+1)+7) = 2^(3*(N+1))*128 := by rw [Nat.pow_add]
    have b2 := pw (N+1)
    have b3 : 1 ≤ 5^(N+1) := Nat.one_le_pow _ _ (by decide)
    have b4 := fgh2_pow (x:=fgh 2 N) (Nat.le_trans (by omega) (fgh_ge 2 N))
    show 5^(N+1)+107 ≤ _; omega
  have a3 : 2^(c+107) ≤ fgh 6 N := by
    have g : 1 ≤ fgh 2 (fgh 2 N) := Nat.le_trans (by omega) a2
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) a2) (Nat.le_trans (fgh2_pow g) ?_)
    exact Nat.le_trans (fgh_three (by omega)) (fgh_lvl (by decide) (by omega))
  have a4 : 2^(c+107) = 2^(c+100)*128 := by rw [show c+107 = c+100+7 by omega,Nat.pow_add]
  have a5 : c+101 ≤ 2^(c+100) := Nat.lt_two_pow_self
  let lv := 2^(c+100)
  have u1 : lv*128 ≤ x j := by rw [← a4]; exact Nat.le_trans a3 q
  have big : 101 ≤ lv := Nat.le_trans (by omega) a5
  -- three more functions of level ≤ lv, then one step
  have s1 : fgh (lv+1) (x j) ≤ x (j+1) := Nat.le_trans (fgh_le_B (lv+1) (x j) (by omega)) (step j)
  refine Nat.le_trans ?_ (Nat.le_trans (fgh_three (j:=lv) (x:=x j) (by omega)) s1)
  let v := fgh lv (x j)
  have v1 : Φ c ≤ v := fgh_mono _ (by omega)
  have v2 : lv*128 ≤ v := Nat.le_trans u1 (fgh_ge _ _)
  have v3 : 4*v+40 ≤ fgh 2 v := by
    rw [fgh_2]
    have : 8 ≤ 2^v := Nat.le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))
    have := Nat.mul_le_mul_right v this; omega
  have v4 : 1 ≤ fgh 2 v := Nat.le_trans (by omega) v3
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 4*Φ c+40 ≤ fgh 2 v by omega)) (Nat.le_trans (fgh2_pow v4) ?_)
  refine Nat.le_trans (fgh_lvl (j:=lv) (by omega) v4) (fgh_mono _ (fgh_lvl (by omega) (by omega)))

/-- One call of Derive costs two steps of the chain. -/
theorem call {x : Nat → Nat} (up : ∀ j, x j ≤ x (j+1)) (step : ∀ j, B (x j) ≤ x (j+1)) {j N y acc : Nat} (q : Past x j N) (hy : y ≤ N) (ha : acc ≤ N) :
    ∃ f a N', derive f acc y = some a ∧ a ≤ N' ∧ Past x (j+2) N' := by
  have r := reach step q
  let k := Φ (5^(N+1))
  let i := x (j+1)
  have hr : 2^(4*k+40) ≤ i := r
  have le5 : ∀ {c : Nat}, c ≤ 5^(y+1) → Φ c ≤ k := fun h => Φ_mono (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega)))
  have wit : ∀ {r : Tm} {k' : Nat}, Bd k' r → k' ≤ k → ∃ m, Len r m ∧ fgh 7 (max m i) ≤ x (j+2) := fun p l => p.climb step l hr
  -- the longest reduction that x (j+2) allows
  obtain ⟨M0,hM,top⟩ : ∃ M0, fgh 7 (max M0 i) ≤ x (j+2) ∧ ∀ m, fgh 7 (max m i) ≤ x (j+2) → m ≤ M0 := by
    refine top (b:=x (j+2)) ?_ fun m h => Nat.le_trans (Nat.le_trans (Nat.le_max_left m i) (fgh_ge 7 _)) h
    obtain ⟨r,_,b⟩ := (rcd_bd Rcd.ax).1
    obtain ⟨m,_,h⟩ := wit b (le5 (Nat.one_le_pow _ _ (by decide)))
    exact ⟨m,h⟩
  let e := max M0 i
  have i1 : N ≤ i := Nat.le_trans (Nat.le_trans (fgh_ge 6 N) q.2) (up j)
  have ki : k ≤ i := Nat.le_trans (Nat.le_trans (by omega : k ≤ 4*k+40) (Nat.le_of_lt Nat.lt_two_pow_self)) hr
  have e1 : i ≤ e := Nat.le_max_right _ _
  have e2 : 99 ≤ e := Nat.le_trans q.1 (Nat.le_trans i1 e1)
  -- all terms below have size at most s
  let s := k^(2^M0)
  have sz : ∀ {r t : Tm} {k' : Nat}, Reds r t → Bd k' r → k' ≤ k → t.size ≤ s := by
    intro r t k' red b l
    obtain ⟨m,h1,h2⟩ := wit b l
    have hk : 1 ≤ k := Nat.le_trans (by have := b.1; omega) l
    have hs : r.size ≤ k := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := b; omega
    exact Nat.le_trans (red.size h1) (Nat.le_trans (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_right hk (Nat.pow_le_pow_right (by decide) (top m h2))))
  have s1 : s ≤ fgh 3 e := by
    refine Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans ki e1) _) (Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) (fgh3_size (by omega)))
    exact Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  obtain ⟨f,a,d,ha'⟩ := derive_ok (n:=y) (s:=s) (acc:=acc)
    (fun c Γ t T h p => by
      obtain ⟨⟨r,r1,r2⟩,⟨q,q1,q2⟩,g⟩ := rcd_bd p
      refine ⟨sz r1 r2 (le5 h),sz q1 q2 (le5 h),fun A m => ?_⟩
      obtain ⟨a,a1,a2⟩ := g A m
      exact sz a1 a2 (le5 h))
    (fun c c' Γ t u A B h p q => by
      obtain ⟨⟨r,r1,r2⟩,⟨q,q1,q2⟩⟩ := app_bd p q
      obtain ⟨m,h1,_⟩ := wit r2 (le5 h)
      obtain ⟨m',h2,_⟩ := wit q2 (le5 h)
      exact ⟨max m m',(h1.reds r1).mono (Nat.le_max_left _ _),(h2.reds q1).mono (Nat.le_max_right _ _)⟩)
  refine ⟨f,a,fgh 5 e,d,Nat.le_trans ha' ?_,Nat.le_trans e2 (fgh_ge _ _),?_⟩
  · refine Nat.le_trans (fgh_mono 4 ?_) (fgh_two (by omega))
    have t1 : fgh 3 e*4 ≤ fgh 2 (fgh 3 e) := by
      have g := fgh_ge 3 e
      rw [fgh_2,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega)))
    have t2 := fgh_ge 3 e
    have t3 : fgh 2 (fgh 3 e) ≤ fgh 4 e := Nat.le_trans (fgh_up (by omega)) (fgh_two (by omega))
    omega
  · refine Nat.le_trans ?_ hM
    have g := fgh_ge 6 e
    exact Nat.le_trans (fgh_mono 6 (fgh_up (by omega))) (fgh_two (by omega))

/-- Loader's program returns, and its value is smaller than x 12, for any chain with x 1 = 256 that climbs by B. -/
theorem loader_lt12 {x : Nat → Nat} (h1 : x 1 = 256) (up : ∀ j, x j ≤ x (j+1)) (step : ∀ j, B (x j) ≤ x (j+1)) :
    Returns number ∧ number < x 12 := by
  have p2 : Past x 2 99 := by
    refine ⟨Nat.le_refl _,Nat.le_trans (fgh_mono 6 (by decide : 99 ≤ 256)) (Nat.le_trans (fgh_le_B 6 256 (by decide)) ?_)⟩
    have := step 1; rw [h1] at this; exact this
  obtain ⟨f1,a1,n1,d1,l1,p4⟩ := call up step p2 (Nat.le_refl 99) (Nat.zero_le 99)
  obtain ⟨f2,a2,n2,d2,l2,p6⟩ := call up step p4 l1 l1
  obtain ⟨f3,a3,n3,d3,l3,p8⟩ := call up step p6 l2 l2
  obtain ⟨f4,a4,n4,d4,l4,p10⟩ := call up step p8 l3 l3
  obtain ⟨f5,a5,n5,d5,l5,p12⟩ := call up step p10 l4 l4
  have m : main (f1+f2+f3+f4+f5) = some a5 := by
    unfold main
    rw [derive_le (by omega) _ d1]; simp only [Option.bind_eq_bind,Option.bind_some]
    rw [derive_le (by omega) _ d2]; simp only [Option.bind_some]
    rw [derive_le (by omega) _ d3]; simp only [Option.bind_some]
    rw [derive_le (by omega) _ d4]; simp only [Option.bind_some]
    exact derive_le (by omega) _ d5
  have ret : Returns a5 := ⟨_,m⟩
  rw [number_eq ret]
  refine ⟨ret,Nat.lt_of_le_of_lt l5 (Nat.lt_of_lt_of_le ?_ p12.2)⟩
  · have h := p12.1
    have := fgh_mono 1 (Nat.le_refl n5)
    refine Nat.lt_of_lt_of_le (?_ : n5 < fgh 1 n5) (fgh_lvl (by decide) (by omega))
    rw [fgh_one]; omega
/-- The same with x 16, the bound that the terms compute. -/
theorem loader_lt {x : Nat → Nat} (h1 : x 1 = 256) (up : ∀ j, x j ≤ x (j+1)) (step : ∀ j, B (x j) ≤ x (j+1)) :
    Returns number ∧ number < x 16 := by
  obtain ⟨a,b⟩ := loader_lt12 h1 up step
  exact ⟨a,Nat.lt_of_lt_of_le b (Nat.le_trans (up 12) (Nat.le_trans (up 13) (Nat.le_trans (up 14) (up 15))))⟩
/-- A chain with x 0 = 2 and x 1 = 256 that climbs by B is increasing. -/
theorem chain_up {x : Nat → Nat} (h0 : x 0 = 2) (h1 : x 1 = 256) (step : ∀ j, B (x j) ≤ x (j+1)) : ∀ j, x j ≤ x (j+1) := by
  have big : ∀ j, 256 ≤ x (j+1) := fun j => by
    induction j with
    | zero => rw [h1]; exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (Nat.le_trans (fgh_ge 0 _) (Nat.le_trans (fgh_le_B 0 _ (by omega)) (step (j+1))))
  intro j; cases j with
  | zero => rw [h0,h1]; decide
  | succ j => have := big j; exact Nat.le_trans (fgh_ge 0 _) (Nat.le_trans (fgh_le_B 0 _ (by omega)) (step (j+1)))
end FiniteTypes
#print axioms FiniteTypes.loader_lt12
