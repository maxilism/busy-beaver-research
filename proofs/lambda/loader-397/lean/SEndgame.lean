-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Rounds

/- Two scheduled steps bound a call of derive. Based on hzyhhzy's extraction method. -/
set_option autoImplicit false
namespace BBZ.DOne.Sched
open FiniteTypes Loader
open BBZ.Free (threshold)

def Step (i y : Nat) : Prop :=
  (∀ {K P d : Nat} {R : Nat → Nat → Prop}, RTree K P d [(bound R).neg] →
    threshold K P d ≤ i → ∃ w, w ≤ y ∧ R i w) ∧
  (∀ m j : Nat, j < 2^m → 2*m+73 ≤ i → fgh j i ≤ y)

theorem Step.le {i y : Nat} (step : Step i y) (h : 99 ≤ i) : i ≤ y :=
  Nat.le_trans (fgh_ge 0 i) (step.2 0 0 (by decide) (by omega))

theorem Step.boundCall (trees : RestrictedBd) {i y k k' : Nat} {r : Tm}
    (step : Step i y) (p : Bd k' r) (l : k' ≤ k) (h : fgh 101 k ≤ i) :
    ∃ m, Len r m ∧ fgh 7 (max m i) ≤ y := by
  obtain ⟨K,P,d,e,t⟩ := trees p
  have ok := Nat.le_trans e (Nat.le_trans (fgh_mono 101 l) h)
  obtain ⟨w,b,m,a,c⟩ := step.1 t ok
  exact ⟨m,a,Nat.le_trans c b⟩

theorem Step.ready {X Y N : Nat} (step : Step X Y)
    (hN : 99 ≤ N) (q : fgh 6 N ≤ X) : fgh 101 (Φ (5^(N+1))) ≤ Y := by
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
  have u1 : lv*128 ≤ X := by rw [← a4]; exact Nat.le_trans a3 q
  have big : 101 ≤ lv := Nat.le_trans (by omega) a5
  have s1 : fgh (lv+1) X ≤ Y := step.2 (lv+1) (lv+1) Nat.lt_two_pow_self (by omega)
  have t : Φ c ≤ fgh lv X := fgh_mono _ (by omega)
  have g : 1 ≤ Φ c := Nat.le_trans (by decide) (Φ_big c).1
  exact Nat.le_trans (fgh_lvl big g)
    (Nat.le_trans (fgh_mono lv t) (Nat.le_trans (fgh_two (by omega)) s1))

theorem twoSteps (trees : RestrictedBd) {x : Nat → Nat} {j N y acc : Nat}
    (before : Step (x j) (x (j+1))) (after : Step (x (j+1)) (x (j+2)))
    (q : Past x j N) (hy : y ≤ N) (ha : acc ≤ N) :
    ∃ f a N', derive f acc y = some a ∧ a ≤ N' ∧ Past x (j+2) N' := by
  have r := before.ready q.1 q.2
  let k := Φ (5^(N+1))
  let i := x (j+1)
  have hr : fgh 101 k ≤ i := r
  have le5 : ∀ {c : Nat}, c ≤ 5^(y+1) → Φ c ≤ k := fun h => Φ_mono (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega)))
  have wit : ∀ {r : Tm} {k' : Nat}, Bd k' r → k' ≤ k → ∃ m, Len r m ∧ fgh 7 (max m i) ≤ x (j+2) := fun p l => after.boundCall trees p l hr
  -- the longest reduction that x (j+2) allows
  obtain ⟨M0,hM,top⟩ : ∃ M0, fgh 7 (max M0 i) ≤ x (j+2) ∧ ∀ m, fgh 7 (max m i) ≤ x (j+2) → m ≤ M0 := by
    refine top (b:=x (j+2)) ?_ fun m h => Nat.le_trans (Nat.le_trans (Nat.le_max_left m i) (fgh_ge 7 _)) h
    obtain ⟨r,_,b⟩ := (rcd_bd Rcd.ax).1
    obtain ⟨m,_,h⟩ := wit b (le5 (Nat.one_le_pow _ _ (by decide)))
    exact ⟨m,h⟩
  let e := max M0 i
  have i1 : N ≤ i := Nat.le_trans (Nat.le_trans (fgh_ge 6 N) q.2) (before.le (Nat.le_trans q.1 (Nat.le_trans (fgh_ge 6 N) q.2)))
  have ki : k ≤ i := Nat.le_trans (fgh_ge _ _) hr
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

theorem sixteenBy (trees : RestrictedBd) {x : Nat → Nat} (h1 : 99 ≤ x 1)
    (step : ∀ j, 1 ≤ j → j < 16 → 99 ≤ x j → Step (x j) (x (j+1))) :
    Returns number ∧ number < x 16 := by
  have big (j : Nat) (l : 1 ≤ j) (h : j ≤ 16) : 99 ≤ x j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases z : j = 0
      · subst j; exact h1
      have a := ih (by omega) (by omega)
      exact Nat.le_trans a ((step j (by omega) (by omega) a).le a)
  have s (j : Nat) (l : 1 ≤ j) (h : j < 16) := step j l h (big j l (by omega))
  have p2 : Past x 2 99 :=
    ⟨Nat.le_refl _,Nat.le_trans (fgh_mono 6 h1) ((s 1 (by decide) (by decide)).2 3 6 (by decide) (by omega))⟩
  obtain ⟨f1,a1,n1,d1,l1,p4⟩ := twoSteps trees
    (s 2 (by decide) (by decide)) (s 3 (by decide) (by decide)) p2 (Nat.le_refl 99) (Nat.zero_le 99)
  obtain ⟨f2,a2,n2,d2,l2,p6⟩ := twoSteps trees
    (s 4 (by decide) (by decide)) (s 5 (by decide) (by decide)) p4 l1 l1
  obtain ⟨f3,a3,n3,d3,l3,p8⟩ := twoSteps trees
    (s 6 (by decide) (by decide)) (s 7 (by decide) (by decide)) p6 l2 l2
  obtain ⟨f4,a4,n4,d4,l4,p10⟩ := twoSteps trees
    (s 8 (by decide) (by decide)) (s 9 (by decide) (by decide)) p8 l3 l3
  obtain ⟨f5,a5,n5,d5,l5,p12⟩ := twoSteps trees
    (s 10 (by decide) (by decide)) (s 11 (by decide) (by decide)) p10 l4 l4
  have m : main (f1+f2+f3+f4+f5) = some a5 := by
    unfold main
    rw [derive_le (by omega) _ d1]; simp only [Option.bind_eq_bind,Option.bind_some]
    rw [derive_le (by omega) _ d2]; simp only [Option.bind_some]
    rw [derive_le (by omega) _ d3]; simp only [Option.bind_some]
    rw [derive_le (by omega) _ d4]; simp only [Option.bind_some]
    exact derive_le (by omega) _ d5
  have ret : Returns a5 := ⟨_,m⟩
  rw [number_eq ret]
  have up (j : Nat) (l : 1 ≤ j) (h : j < 16) := (s j l h).le (big j l (by omega))
  have last : x 12 ≤ x 16 := Nat.le_trans (up 12 (by decide) (by decide))
    (Nat.le_trans (up 13 (by decide) (by decide)) (Nat.le_trans (up 14 (by decide) (by decide))
      (up 15 (by decide) (by decide))))
  refine ⟨ret,Nat.lt_of_le_of_lt l5 (Nat.lt_of_lt_of_le ?_ (Nat.le_trans p12.2 last))⟩
  · have h := p12.1
    have := fgh_mono 1 (Nat.le_refl n5)
    refine Nat.lt_of_lt_of_le (?_ : n5 < fgh 1 n5) (fgh_lvl (by decide) (by omega))
    rw [fgh_one]; omega

#print axioms sixteenBy
end BBZ.DOne.Sched
