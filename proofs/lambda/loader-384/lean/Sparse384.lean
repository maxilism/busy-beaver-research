-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import ColdReader
set_option autoImplicit false
namespace BBZ.DOne.ColdReader.Sparse
open BBZ.Head BBZ.Beta Driver
open T397 (chain)
open Phys hiding cross

/-- Radices after the first round have this form. -/
def Big (n : Nat) : Prop := ∃ j : Nat, n = 256^(256^j)
theorem Big.pow {n m : Nat} (a : Big n) (b : Big m) : Big (n^m) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i + 256^j,by rw [Nat.pow_add, Nat.pow_mul]⟩

theorem Big.large {n : Nat} (b : Big n) : 256 ≤ n := by
  obtain ⟨j,rfl⟩ := b
  exact pow_ge (by decide) (Nat.pow_pos (by decide))

theorem closed [Ladder] {o h n y : Nat} {T : Tab} (b : Big o)
    (r : RunG o h T n y) (a : Big n) : Big y := by
  induction r using RunG.rec
    (motive_2 := fun _ _ n _ m y _ => Big n → Big m → Big y) with
  | zero => exact a.pow b
  | next _ _ ih ig => exact ig (ih a a)
  | done => assumption
  | reject _ _ ih =>
    rename_i u v
    exact ih u (v.pow u)
  | invoke _ _ _ _ _ ih ig =>
    rename_i u v
    exact ig u (ih v)

def HasRound (o y : Nat) := ∃ L : Ladder,
  (∀ k, 0 < k → k < o → @RunG L o k [] o (L.lab o (lev o k))) ∧ @RunG L o o [] o y

def Needed : Prop := ∀ o, Big o → ∃ y, HasRound o y

theorem smallRound : HasRound 2 256 := ⟨small,small_ok⟩
theorem startBig : Big 256 := ⟨0,by rw [Nat.pow_zero,Nat.pow_one]⟩

/-- Arbitrary off-orbit values can be filled in by the counter ladder.
The 384 driver is only ever applied to a radix on its own orbit. -/
noncomputable def next (H : Needed) (o : Nat) : Nat := by
  classical
  exact if h : Big o then (H o h).choose else if o = 2 then 256 else Tow.R o

theorem two (H : Needed) : next H 2 = 256 := by
  have n : ¬Big 2 := fun h => by have := h.large; omega
  rw [next,dite_eq_right n,ite_eq_left rfl]

theorem spec (H : Needed) {o : Nat} (h : Big o) : HasRound o (next H o) := by
  rw [next,dite_eq_left h]
  exact (H o h).choose_spec

theorem visit (H : Needed) (j : Nat) : chain (next H) j = 2 ∨ Big (chain (next H) j) := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    right
    change Big (next H (chain (next H) j))
    rcases ih with e | b
    · rw [e,two]; exact startBig
    · obtain ⟨L,_,r⟩ := spec H b
      exact @closed L _ _ _ _ _ b r b

theorem lower (H : Needed) (j : Nat) : 2 ≤ chain (next H) j := by
  rcases visit H j with e|b
  · rw [e]; exact Nat.le_refl _
  · exact Nat.le_trans (by decide : 2 ≤ 256) b.large

theorem larger (H : Needed) : Loader.number < chain (next H) 16 := by
  apply Tow.ifCross
  · rw [two]; decide
  · intro a o p q
    by_cases b : Big o
    · obtain ⟨L,_,r⟩ := spec H b
      exact @Phys.cross L _ _ _ _ p q (Nat.le_refl o) r
    · rw [next,dite_eq_right b,ite_eq_right (show o ≠ 2 by omega)]
      exact Tow.crossTower p q

theorem chain_num (H : Needed) : Has [] program (Num (chain (next H) 16)) := by
  apply lets
  have R := (two_ok (e:=[])).here []
  have N : Has [.close ColdReader.two []] (0 ⬝ 0 ⬝ 0) (Num 16) :=
    Head.power (Head.power R R) R
  have P : Has [.close ColdReader.two []] driver (Step (fun j => Num (chain (next H) j))) := by
    apply universal; intro j
    have hj : HasRound (chain (next H) j) (next H (chain (next H) j)) := by
      rcases visit H j with e|b
      · rw [e,two]; exact smallRound
      · exact spec H b
    obtain ⟨L,r,g⟩ := hj
    exact @driver_ok L _ _ _ (lower H j) r g
  exact ap (ap (numeral N (fun j => Num (chain (next H) j))) P) R

/-- The hypothesis concerns positive saved heights on the restricted radices.
    Finish384 supplies it in the proof of needed. -/
theorem conditional384 (H : Needed) :
    ∃ Y, Loader.number < Y ∧
      (∀ u, (Audit.Many program u ∧ Audit.redexFree u = true) ↔ u = church Y) ∧
      (Audit.encode (church Y)).length = 5*Y+6 := by
  obtain ⟨red,nf,len,uniq⟩ := Beta.exact_of_num (chain_num H) (lower H 16)
  refine ⟨_,larger H,?_,?_⟩
  · intro v
    refine ⟨fun e => uniq v ((Audit.many_iff _ _).mp e.1) ((Audit.normal_iff _).mpr e.2),?_⟩
    rintro rfl
    exact ⟨(Audit.many_iff _ _).mpr red,(Audit.normal_iff _).mp nf⟩
  · rw [Audit.encode_length,len]
#print axioms closed
#print axioms conditional384
end BBZ.DOne.ColdReader.Sparse
