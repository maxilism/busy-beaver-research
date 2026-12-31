-- maxilism | CC BY 4.0 for original contributions
import LaverBasic

namespace LaverStacks

theorem opBound {N : Nat} (t : Table N) (a b : Nat) (ha : 1 ≤ a) (hA : a ≤ N)
    (hb : 1 ≤ b) (hB : b ≤ N) : 1 ≤ t.op a b ∧ t.op a b ≤ N := by
  rcases Nat.eq_or_lt_of_le hA with rfl | h
  · rw [t.top b hb hB]
    exact ⟨hb, hB⟩
  obtain ⟨lo, hi⟩ := t.bounds a b ha h hb hB
  exact ⟨Nat.le_trans ha (Nat.le_of_lt lo), hi⟩

private theorem down {N : Nat} {motive : (a : Nat) → 1 ≤ a → a ≤ N → Prop}
    (step : ∀ a ha hA, (∀ d (hd : a < d) (hD : d ≤ N),
      motive d (Nat.le_trans ha (Nat.le_of_lt hd)) hD) → motive a ha hA)
    (a : Nat) (ha : 1 ≤ a) (hA : a ≤ N) : motive a ha hA := by
  suffices ∀ (n a : Nat) (ha : 1 ≤ a) (hA : a ≤ N), N ≤ n + a → motive a ha hA from
    this N a ha hA (by omega)
  intro n
  induction n with
  | zero =>
    intro a ha hA hn
    exact step a ha hA (by intro d hd hD; omega)
  | succ n ih =>
    intro a ha hA hn
    exact step a ha hA (fun d hd hD => ih d (by omega) hD (by omega))

theorem ld {N : Nat} (t : Table N) (L : Last t) (a b c : Nat)
    (ha : 1 ≤ a) (hA : a ≤ N) (hb : 1 ≤ b) (hB : b ≤ N) (hc : 1 ≤ c) (hC : c ≤ N) :
    t.op a (t.op b c) = t.op (t.op a b) (t.op a c) := by
  induction a, ha, hA using down generalizing b c with
  | step a ha hA ia =>
    rcases Nat.eq_or_lt_of_le hA with rfl | hAN
    · obtain ⟨lo, hi⟩ := opBound t b c hb hB hc hC
      rw [t.top _ lo hi, t.top _ hb hB, t.top _ hc hC]
    induction b, hb, hB using down generalizing c with
    | step b hb hB ib =>
      rcases Nat.eq_or_lt_of_le hB with rfl | hBN
      · obtain ⟨lo, hi⟩ := opBound t a c ha hA hc hC
        rw [t.top _ hc hC, L a ha hA, t.top _ lo hi]
      induction c with
      | zero => omega
      | succ c ic =>
        rcases Nat.eq_zero_or_pos c with rfl | hc1
        · rw [t.first _ hb hBN, t.first _ ha hAN, t.next a b ha hAN hb hBN]
        have hcN : c < N := by omega
        obtain ⟨ab, abN⟩ := t.bounds a b ha hAN hb hB
        obtain ⟨bc, bcN⟩ := t.bounds b c hb hBN hc1 (Nat.le_of_lt hcN)
        obtain ⟨ac, acN⟩ := t.bounds a c ha hAN hc1 (Nat.le_of_lt hcN)
        rw [t.next b c hb hBN hc1 hcN, ib _ bc bcN (b+1) (by omega) hBN,
            ic hc1 (by omega), t.next a b ha hAN hb hBN, t.next a c ha hAN hc1 hcN,
            ia _ ab abN _ _ (by omega) acN (by omega) hAN]

theorem rowShift {N : Nat} (t : Table N) (a P j : Nat) (ha : 1 ≤ a) (hA : a ≤ N)
    (hp : 1 ≤ P) (hz : t.op a P = N) (hj : 1 ≤ j) (hJ : P + j ≤ N) :
    t.op a (P + j) = t.op a j := by
  rcases Nat.eq_or_lt_of_le hA with rfl | hAN
  · rw [t.top P hp (by omega)] at hz
    omega
  induction j with
  | zero => omega
  | succ j ih =>
    rw [← Nat.add_assoc, t.next a (P+j) ha hAN (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [Nat.add_zero, hz, t.top _ (by omega) hAN, t.first _ ha hAN]
    rw [ih hj1 (by omega), t.next a j ha hAN hj1 (by omega)]

private theorem minimal {p : Nat → Prop} (n : Nat) (h : p n) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ p j
    · obtain ⟨j, hj, pj⟩ := e
      exact ih j hj pj
    exact ⟨n, h, fun j pj => Nat.le_of_not_lt (fun lt => e ⟨j, lt, pj⟩)⟩

theorem zdiv {N : Nat} (t : Table N) (L : Last t) (a : Nat) (ha : 1 ≤ a) (hA : a ≤ N) :
    ∃ P, 1 ≤ P ∧ P ∣ N ∧ ∀ b, 1 ≤ b → b ≤ N → (t.op a b = N ↔ P ∣ b) := by
  have hN := Nat.le_trans ha hA
  obtain ⟨P, ⟨hp, hz⟩, hmin⟩ := minimal (p := fun j => 1 ≤ j ∧ t.op a j = N) N ⟨hN, L a ha hA⟩
  have iffP : ∀ b, 1 ≤ b → b ≤ N → (t.op a b = N ↔ P ∣ b) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb hB
      rcases Nat.lt_trichotomy b P with lt | rfl | gt
      · exact iff_of_false (fun h => Nat.not_le_of_lt lt (hmin b ⟨hb, h⟩))
          (fun h => Nat.not_le_of_lt lt (Nat.le_of_dvd hb h))
      · exact iff_of_true hz (Nat.dvd_refl _)
      have add : P + (b - P) = b := by omega
      have h := rowShift t a P (b - P) ha hA hp hz (by omega) (by omega)
      rw [add] at h
      rw [h, ih _ (by omega) (by omega) (by omega), Nat.dvd_add_iff_right (Nat.dvd_refl P), add]
  exact ⟨P, hp, (iffP N hN (Nat.le_refl N)).mp (L a ha hA), iffP⟩

end LaverStacks

#print axioms LaverStacks.opBound
#print axioms LaverStacks.ld
#print axioms LaverStacks.rowShift
#print axioms LaverStacks.zdiv
