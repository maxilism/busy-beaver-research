-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Table397
/- The inverse search sees the shaded table. It skips the continuation in each row. -/
set_option autoImplicit false
namespace BBZ.DOne.T397
open BBZ.Head Driver Rev
open BBZ.Code (Lab ladder lab_up lab_more lab_use ladder_cl ge_ok lt_ok lt_rem cross
  lab_orth tow_any two' three)
noncomputable section
variable {o n m j a b i x y : Nat} {t s : Row} {T U : Tab} {A B : Cand} {e : Head.Env} {u v z : E}

theorem tower_add (h : Real (.close u e) (Lab a)) :
    Has e u (ladder A b ⇾ ladder A (b+a)) :=
  lab_use h (fun k => ladder A (b+k)) ((ladder_cl A).shift b)

theorem compare_lo (hy : Has e u (Lab y)) (hi : Has e v (Lab i)) (hx : Has e z (Lab x))
    (hj : Has e 0 A) (l : y ≤ x) :
    Has e (u ⬝ v ⬝ (z ⬝ 0)) (ladder A (i+x-y)) := by
  have c := cross (A:=Lab i) (B:=A) (k:=x-y) (S:=ladder A (x-y+i))
    (fun _ h => lab_use h (fun k => ladder A (x-y+k)) ((ladder_cl A).shift _)) y _ (lab_up hy hi)
  rw [show y+(x-y)=x by omega,show x-y+i=i+x-y by omega] at c
  exact ap c (lab_up hx hj)

/- In context j,D,p,x,v,P,i,k,f,... with i the actor's own birth.
   On a miss the first exit skips the crossing payload and the second exit,
   then returns the accumulator. A hit skips its payload and accumulator. -/
theorem probeTest (hx : Has e 3 (Lab x)) (hi : Has e 6 (Lab i))
    (hy : Has e (8 ⬝ (2 ⬝ 0)) (Lab y)) (hj : Has e 0 (Lab j)) (ht : Has e 2 (Lab j ⇾ B))
    (pj : 1 ≤ j) (A : Cand) :
    Has e (0 ⬝ three 0 ⬝ (8 ⬝ (2 ⬝ 0) ⬝ 6 ⬝ (3 ⬝ 0)) ⬝ two' (4 ⬝ 2))
      (A ⇾ if y ≤ x ∧ j > i+x-y then B else A) := by
  have miss : ∀ k, j ≤ k → Has e (8 ⬝ (2 ⬝ 0) ⬝ 6 ⬝ (3 ⬝ 0)) (ladder anyC k) →
      Has e (0 ⬝ three 0 ⬝ (8 ⬝ (2 ⬝ 0) ⬝ 6 ⬝ (3 ⬝ 0)) ⬝ two' (4 ⬝ 2)) (A ⇾ A) := by
    intro k le w
    refine ap (ge_ok le (lab_up hj ?_) w) (trivialC _)
    exact lam fun _ _ => lam fun _ _ => identity _
  split
  · rename_i h
    have he : Has e (two' (4 ⬝ 2)) (anyC ⇾ A ⇾ B) := lam fun _ _ => lam fun _ _ =>
      ap ((ht.there _).there _) ((hj.there _).there _)
    have hh : Has e 0 (ladder anyC (j-(i+x-y)-1) ⇾ (anyC ⇾ A ⇾ B) ⇾ A ⇾ B) := by
      refine lab_orth pj hj ?_
      intro c hc
      obtain ⟨d,e⟩ : ∃ d, j-(i+x-y)-1+j=d+1 := ⟨j-(i+x-y)-1+j-1,by omega⟩
      rw [e] at hc; exact tow_any hc
    exact ap (lt_rem h.2 (lab_up hj (trivialC _)) (compare_lo hy hi hx hh h.1)) he
  · rename_i h
    by_cases l : y ≤ x
    · exact miss _ (by omega : j ≤ i+x-y) (compare_lo hy hi hx (trivialC _) l)
    · exact miss (y-x-1+j) (by omega)
        (lt_rem (Nat.lt_of_not_ge l) (lab_up hy (trivialC _)) (lab_up hx (tower_add hj)))

def hitStep (o : Nat) (t : Row) (i x a : Nat) (s : Row) :=
  if matchesAt o t i x s then tag o s else a

/-- Here t is the actor already interpreted numerically in the shaded table.
    s is a raw source row, so its observed level is lev o s.k. -/
theorem probe_ok (ho : 2 ≤ o) (hf : Has e 5 (FnL t.f)) (hi : Has e 3 (Lab i)) (hx : Has e 0 (Lab x))
    (s : Row) (a : Nat) : Has e probe (RC o s (Lab a ⇾ Lab (hitStep o t i x a (sh o s)))) := by
  apply lam; intro c hc
  apply lam; intro d _
  apply lam; intro j hj
  have p : Has (j::d::c::e) 2 (Lab (birth o (lev o s.k)) ⇾ Lab (tag o (sh o s))) :=
    lookup (j:=2) rfl (hc.special _)
  have h := probeTest (((hx.there c).there d).there j) (((hi.there c).there d).there j)
    (ap ((((hf.there c).there d).there j).special _) (ap p (hj.here _))) (hj.here _) p
    (show 1 ≤ birth o (lev o s.k) from Nat.pow_pos (by omega)) (Lab a)
  unfold hitStep; rw [apply_ite Lab]; exact h

theorem probe_all (ho : 2 ≤ o) (hf : Has e 5 (FnL t.f)) (hi : Has e 3 (Lab i)) (hx : Has e 0 (Lab x))
    (a : Nat) (T : Tab) : spec o T (.close probe e) (Lab a) (Lab ((shade o T).foldl (hitStep o t i x) a)) := by
  induction T generalizing a with
  | nil => rw [shade_nil]; exact spec_nil.mpr rfl
  | cons s T ih =>
    rw [shade_cons,List.foldl_cons]
    exact spec_cons.mpr ⟨_,probe_ok ho hf hi hx s a,ih _⟩

theorem multiply (hx : Has e u (Lab x)) (hn : Has e v (Num n)) : Has e (v ⬝ u) (Lab (n*x)) := by
  rintro s d ⟨P,st,b⟩
  have step : Has e u (Step fun k => P (k*x)) := by
    apply universal; intro k
    have h := lab_use hx (fun l => P (k*x+l)) (st.shift _)
    simpa only [Nat.succ_mul,Nat.add_zero] using h
  have h := ap (numeral hn (fun k => P (k*x))) step
  simp only [Nat.zero_mul] at h
  exact h b

/-- `Code.ge_ok` with an arbitrary terminal candidate in the right tower.
    On acceptance the right tower is already formed over the multiplier. -/
private theorem ge_right (le : a ≤ b) (hp : Has e u (ladder (anyC ⇾ A) a))
    (hq : Has e v (ladder B b)) : Has e (u ⬝ v) A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ap (cross ?_ a _ hp) hq
  rintro c h s d ⟨x,t,rfl,_,p⟩
  exact h ⟨x,t,rfl,trivialC _,p⟩

theorem look_ok (ho : 2 ≤ o) (hf : Has e 4 (FnL t.f)) (hv : Has e 0 (Table o t.src))
    (hi : Has e 2 (Lab i)) (hp : Has e 1 (ladder (anyC ⇾ Num n) (i-1))) (pi : 0 < i) :
    Has e look (FnL (rename o n (sh o t) i)) := by
  apply universal; intro x
  apply lam; intro c hc
  have hx := hc.here e
  -- The flipped gate supplied i−1 boxes. With x on the left, equality
  -- x=i−1 selects the bare x, giving the original threshold x<i.
  have start : Has (c::e) (0 ⬝ two' 0 ⬝ 2 ⬝ 0) (Lab (if x < i then x else n*x)) := by
    split
    · rename_i l
      have b : Has (c::e) (two' 0) (anyC ⇾ Lab x ⇾ Lab x) := lam fun _ _ => identity _
      have le : x ≤ i-1 := by omega
      exact ap (ge_right le (lab_up hx b) (hp.there c)) hx
    · rename_i l
      have lt : i-1 < x := by omega
      have val : Has (c::e) (0 ⬝ two' 0 ⬝ 2) (Num n) :=
        lt_ok lt (lab_up hx (trivialC _)) (hp.there c)
      exact multiply hx val
  exact ap (fold (hv.there _) (probe_all (t:=sh o t) ho (hf.there _) (hi.there _) hx _ t.src)) start

#print axioms look_ok
end
end BBZ.DOne.T397
