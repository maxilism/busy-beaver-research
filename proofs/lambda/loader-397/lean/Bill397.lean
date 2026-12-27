-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Charge397
import Rows397
/- Pay for the initial scheduled power with an anchor outside the projection. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {a O n N m M h H k i x y Y z Z : Nat} {t u : Row} {A B T U V : Tab} {R S : Rel}

private theorem anchor_head (O k : Nat) :
    ∃ W, anchors O (k+1) = Row.mk (lev O 0) [] id :: W := by
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨W,w⟩ := ih
    rw [anchors,put,w]
    exact ⟨_,rfl⟩

theorem Picks.strip (p : Picks a O n R i T (Row.mk (lev O 0) [] id :: V)) (ha : 2 ≤ a) :
    Picks a O n R i T V := by
  cases p with
  | nil => exact .nil
  | skip q => exact q
  | pair link _ =>
    have e : lev O (lev O 0) = a+i := link.eq
    unfold lev at e; omega

theorem Rep.pick (p : Rep a O n (k+1) R T U) (ha : 2 ≤ a) (l : k<a) :
    ∃ u V, U = u::V ∧ Picks a O n R k T V := by
  obtain ⟨W,w⟩ := anchor_head O k
  obtain ⟨B,b⟩ := p.2.1
  rw [w,List.cons_append] at b
  have q := p.2.2.pick l
  rw [b] at q
  exact ⟨_,_,b,q.strip ha⟩

/-- Pay the old initial self-power with the first, unselected job. At
    startup the old budget x is a, but the dictionary bound n is a^a. -/
theorem opening (p : Rep a O n (k+1) R T U) (ha : 2 ≤ a) (l : k<a)
    (hx : 2 ≤ x) (e : 2*x+2 ≤ N) (s : SweepG O H U N U N Y) :
    ∃ V M, Picks a O n R k T V ∧ 2*x^x+2 ≤ M ∧ SweepG O H U N V M Y := by
  obtain ⟨u,V,eq,pick⟩ := p.pick ha l
  subst U
  have le : x ≤ N := by omega
  obtain ⟨M,q,r⟩ := charge s hx le le
  exact ⟨_,_,pick,Nat.le_trans (powers hx hx e (Nat.le_refl _)) q,r⟩

/-- Walk past unused physical jobs, stopping at the selected sibling. -/
theorem selected (p : Picks a O n R k (t::A) V) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (s : SweepG O H U N V M Y) :
    ∃ u S B x, Pair a O n R S k t u ∧ Picks a O n R k A B ∧
      M ≤ x ∧ SweepG O H U N (u::B) x Y := by
  induction V generalizing M with
  | nil => cases p
  | cons u V ih =>
    cases p with
    | pair q e => exact ⟨_,_,_,M,q,e,Nat.le_refl _,s⟩
    | skip p =>
      obtain ⟨m,l,r⟩ := charge s (Nat.le_refl _) hN hM
      have g : M ≤ m := Nat.le_trans (pow_ge hM (by decide)) l
      obtain ⟨v,S,B,x,d,e,f,z⟩ := ih p (Nat.le_trans hM g) r
      exact ⟨v,S,B,x,d,e,Nat.le_trans g f,z⟩

/-- A realigned call pays for an entire old run. -/
def Covers (a O h : Nat) (T : Tab) (n y : Nat) :=
  ∀ ⦃N U R Y⦄, Rep a O n h R T U → 2*n+2 ≤ N →
    RunG O (O-1-a+1) U N Y → 2*y+2 ≤ Y

/-- The entry N and parent U stay fixed as each selected job increases M. -/
def Bill (a O k : Nat) (T : Tab) (n : Nat) (A : Tab) (m y : Nat) :=
  ∀ ⦃N H U V R M Y⦄, Rep a O n (k+1) R T U → Picks a O n R k A V →
    n ≤ N → 2*m+2 ≤ M → SweepG O H U N V M Y → 2*y+2 ≤ Y

#print axioms opening
#print axioms selected
end BBZ.DOne.Rev
