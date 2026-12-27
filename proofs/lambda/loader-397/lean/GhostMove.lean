-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Ghost
import DriverMove
/- Instantiate the virtual support relation without positions or height bounds. -/
set_option autoImplicit false
namespace BBZ.DOne.Ghost
open Driver Labels
variable {o n m x k r : Nat} {T : Tab} {t s : Row}

/-- Every virtual read is a properly tinted label below the entry counter. -/
def Bound (o n : Nat) (T : Tab) := ∀ ⦃x k⦄, Use o T x k → Tag o (exp o k) x ∧ x < n

theorem Use.lt (e : Use o T x k) : k < o := by
  induction e with
  | pure l => exact l
  | sub _ _ ih | image _ _ ih => exact ih

theorem Bound.relax (a : Bound o n T) (b : n ≤ m) : Bound o m T :=
  fun _ _ e => ⟨(a e).1,Nat.lt_of_lt_of_le (a e).2 b⟩

theorem emptyBound (ho : 2 ≤ o) (f : Fuel o n) : Bound o n [] := by
  intro x k e
  cases e with
  | pure l => exact ⟨Tag.born (by unfold exp; omega),birth_lt ho f k⟩
  | sub b _ | image b _ => cases b

theorem Bound.grow (a : Bound o n T) (k : Nat) : Bound o n (put k T) := by
  intro x j e
  apply a
  cases e with
  | pure l => exact .pure l
  | sub b u =>
    rcases List.mem_append.mp b with b|b
    · exact .sub b u
    cases List.mem_singleton.mp b; exact u
  | image b u =>
    rcases List.mem_append.mp b with b|b
    · exact .image b u
    cases List.mem_singleton.mp b; exact u

/-- Clamping also permits arbitrary tables in the numeric upper-bound proof.
   For an actual generated row the level is already < o. -/
def rank (o : Nat) (t : Row) := min t.k (o-1)

theorem rank_lt (ho : 2 ≤ o) (t : Row) : rank o t < o := by unfold rank; omega

theorem birth_rank (o : Nat) (t : Row) : birth o (rank o t) = birth o t.k := by
  unfold birth exp rank; congr 1; omega

theorem Use.tag (ho : 2 ≤ o) (b : s ∈ T) : Use o T (Driver.tag o s) (rank o s) := by
  unfold Driver.tag; rw [←birth_rank]; exact .image b (.pure (rank_lt ho _))

def accepts (o : Nat) (t s : Row) := t.f (birth o s.k) ≤ 2 * birth o s.k

theorem Bound.fixed (a : Bound o n T) (ho : 2 ≤ o) (b : t ∈ T) (q : accepts o t s) :
    t.f (birth o s.k) = birth o s.k := by
  have g := (a (.image b (.pure (rank_lt ho s)))).1.gap ho
  change _ = birth o (rank o s) ∨ 4 * birth o (rank o s) ≤ _ at g
  rw [birth_rank] at g
  unfold accepts at q; omega

theorem Bound.split (a : Bound o n T) (ho : 2 ≤ o) (f : Fuel o n) (b : t ∈ T)
    (l : r < o) : Split o T t r (rename o n t (birth o r)) := by
  refine ⟨fun x => x / n,?_⟩
  intro x k e
  have p := (a e).1
  have kl := e.lt
  rcases rename_spec o n t (birth o r) x with ⟨_,eq⟩|⟨s,hs,hit',eq⟩
  · rw [eq]; split
    · rename_i sm
      have lt := (birth_ord ho kl l).mp (Nat.lt_of_le_of_lt (TagBound ho p) sm)
      refine .inl ⟨lt,kl,?_,rfl⟩
      obtain ⟨_,y,rfl⟩ := p
      cases y with
      | zero => simp [birth]
      | succ y =>
        have low : o^o ≤ o^(exp o k+o*(y+1)) :=
          Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ]; omega)
        have high : birth o r < o^o := Nat.pow_lt_pow_right ho (by unfold exp; omega)
        omega
    · have pos : 0 < x := Nat.lt_of_lt_of_le
        (show 0 < birth o k from Nat.pow_pos (by omega)) (TagBound ho p)
      refine .inr (.inr ⟨?_,Nat.mul_div_cancel_left _ (Nat.lt_of_lt_of_le (by decide) (f.two ho))⟩)
      intro bad
      exact Nat.not_le_of_lt (a (.sub b bad)).2 (Nat.le_mul_of_pos_right _ pos)
  · have v := Use.tag ho hs
    have w := (a (.image b v)).1
    have test := (hit ho p w (TagBound ho w)).mp (show t.f (tag o s) ≤ x ∧
       birth o (rank o s) > birth o r+x-t.f (tag o s) by rw [birth_rank]; exact hit')
    have same := p.unique ho (test.1 ▸ w)
    have low := (birth_ord ho l v.lt).mp test.2
    have hk : k = rank o s := by unfold exp at same; omega
    rw [eq,hk]; exact .inr (.inl ⟨low,v,test.1⟩)

theorem Bound.ret (a : Bound o n T) (ho : 2 ≤ o) (f : Fuel o n) (b : t ∈ T)
    (q : accepts o t s) (h : Nat) : Child o ⟨t.k,restore o n T t s⟩ ⟨h+1,T⟩ := by
  unfold restore; rw [←birth_rank]
  apply Child.ret b (rank_lt ho s) _ (a.split ho f b (rank_lt ho s))
  rw [birth_rank]; exact a.fixed ho b q

theorem Bound.restore (a : Bound o n T) (ho : 2 ≤ o) (f : Fuel o n) (b : t ∈ T)
    (s : Row) : Bound o (n^n) (Driver.restore o n T t s) := by
  have two := f.two ho
  have boosted := a.relax (pow_ge two (show 1 ≤ n by omega))
  intro x k e
  unfold Driver.restore glue at e
  cases e with
  | pure l => exact boosted (.pure l)
  | sub m z =>
    rcases List.mem_append.mp m with inP|inT
    · exact boosted (.sub b (.sub inP z))
    obtain ⟨w,d,rfl⟩ := List.mem_map.mp inT
    exact boosted (.sub d z)
  | image m z =>
    rcases List.mem_append.mp m with inP|inT
    · exact boosted (.sub b (.image inP z))
    obtain ⟨w,d,rfl⟩ := List.mem_map.mp inT
    have old := Use.image d (show Use o w.src _ k from z)
    have p := (a old).1
    rw [shift_f,Function.comp_apply]
    rcases rename_spec o n t (birth o s.k) _ with ⟨_,eq⟩|⟨v,hv,hit',eq⟩
    · rw [eq]; split
      · exact boosted old
      · refine ⟨fresh p f.res,?_⟩
        have le := Nat.pow_le_pow_right (show 0 < n by omega) two
        rw [Nat.pow_two] at le
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (a old).2 (by omega)) le
    · have vtag := Use.tag ho hv
      have y := (a (.image b vtag)).1
      have xx := (hit ho p y (TagBound ho y)).mp (show t.f (tag o v) ≤ _ ∧
          birth o (rank o v) > _ from by rw [birth_rank]; exact hit')
      rw [eq]
      exact ⟨override ho p (a (.sub b vtag)).1 (xx.1 ▸ y),(boosted (.sub b vtag)).2⟩

#print axioms Bound.ret
#print axioms Bound.restore
end BBZ.DOne.Ghost
