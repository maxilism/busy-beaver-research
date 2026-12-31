-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
-- The first height-zero call raises the counter to the round radix.
import PRise
import PTiny
import PSaved
set_option autoImplicit false
namespace BBZ.DOne.Port384.Spine
open Phys
open Udigit (tm tm_pow tm_lt tm_two tm_zero tm_inj cs rk as as_zero as_one cs_two as_ge as_mono cs_from cs_as rk_succ)

def exitTime (o K : Nat) := as o (K-1)+1

section
variable [Ladder] {o k h c n m x y K d a s : Nat} {T A B : Tab} {t : Row}

theorem sweep_split (r : SweepG o k T n (A++B) m y) :
    ∃ x, SweepG o k T n A m x ∧ SweepG o k T n B x y := by
  induction A generalizing m with
  | nil => exact ⟨m,.done,r⟩
  | cons t A ih => cases r with
    | reject e r => obtain ⟨x,p,q⟩ := ih r; exact ⟨x,.reject e p,q⟩
    | invoke e l b g r => obtain ⟨x,p,q⟩ := ih r; exact ⟨x,.invoke e l b g p,q⟩

theorem sweep_join (p : SweepG o k T n A m x) (q : SweepG o k T n B x y) :
    SweepG o k T n (A++B) m y := by
  induction A generalizing m with
  | nil => cases p; exact q
  | cons t A ih => cases p with
    | reject e r => exact .reject e (ih r)
    | invoke e l b g r => exact .invoke e l b g (ih r)

def Shut (o : Nat) (t : Row) : Prop := 2 * lab o (lev o t.k) ≤ t.f (lab o (lev o t.k))

/-- A sweep over closed rows has exactly one result. -/
theorem shut_sweep (ho : 2 ≤ o) (v : ∀ t ∈ A, Shut o t)
    (r : SweepG o k T (tm o a) A (tm o s) y) : y = tm o (s + A.length*o^a) := by
  induction A generalizing s with
  | nil => cases r; simp
  | cons t A ih => cases r with
    | reject _ r =>
      rw [tm_pow] at r
      rw [ih (fun u e => v u (.tail _ e)) r,List.length_cons,Nat.succ_mul]
      congr 1; omega
    | invoke e _ _ _ _ => exact (Phys.disjoint ho e (v t (.head _))).elim

/-- The table on the first descent of the round of height K, after d descents. -/
def CT (o K : Nat) : Nat → Tab
  | 0 => []
  | d+1 => ret o (tm o (as o d)) (put (K-d-1) (CT o K d)) (Row.mk (K-d-1) (CT o K d) id)

theorem CT_length (d : Nat) : (CT o K d).length = rk d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [CT,ret,glue_length,put_length,Row.mk_src,ih,rk_succ]; omega

structure Ok (o K d : Nat) : Prop where
  shut : ∀ t ∈ CT o K d, Shut o t
  low : ∀ t ∈ CT o K d, K-d ≤ t.k
  high : ∀ t ∈ CT o K d, t.k < K

theorem Ok.zero : Ok o K 0 := by constructor <;> intro t e <;> cases e

/-- The next table is closed as well. The second and third laws of the actor are what is used. -/
theorem Ok.succ (ho : 2 ≤ o) (KO : K ≤ o) (dK : d < K) (p : Ok o K d)
    (w : Laws o (tm o (as o d)) (Row.mk (K-d-1) (CT o K d) id)) : Ok o K (d+1) := by
  have key : ∀ t ∈ CT o K (d+1), Shut o t ∧ K-(d+1) ≤ t.k ∧ t.k < K := by
    intro t e
    rw [CT,ret,glue] at e
    rcases List.mem_append.mp e with e|e
    · have := p.low t e; exact ⟨p.shut t e,by omega,p.high t e⟩
    · obtain ⟨u,b,eq⟩ := List.mem_map.mp e
      clear e; subst eq
      rcases List.mem_append.mp b with e|e
      · have l := p.low u e
        have g := p.high u e
        refine ⟨?_,by rw [shift_k]; omega,g⟩
        have z := w.undo (s:=u) e (by show o-1-u.k < o-1-(K-d-1); omega)
        have v := p.shut u e
        show 2*lab o (lev o u.k) ≤ prename _ _ _ _ (u.f (lab o (lev o u.k)))
        exact Nat.le_trans v (Nat.le_of_eq z.symm)
      · cases List.mem_singleton.mp e
        refine ⟨?_,by show K-(d+1) ≤ K-d-1; omega,by show K-d-1 < K; omega⟩
        show 2*lab o (lev o (K-d-1)) ≤ prename o (tm o (as o d)) (sh o (Row.mk (K-d-1) (CT o K d) id))
          (lab o (lev o (K-d-1))) (lab o (lev o (K-d-1)))
        generalize lab o (lev o (K-d-1)) = I
        rcases prename_spec o (tm o (as o d)) (sh o (Row.mk (K-d-1) (CT o K d) id)) I I with ⟨_,q⟩|⟨s,b,q,_⟩
        · rw [q,ite_eq_right (Nat.lt_irrefl I)]
          exact Nat.mul_le_mul_right I (tm_two ho _)
        · exfalso
          have b' : s ∈ shade o (CT o K d) := b
          rw [Phys.shade_map] at b'
          obtain ⟨u,c,rfl⟩ := List.mem_map.mp b'
          have v : 2*lab o (sh o u).k ≤ ptag o (sh o u) := p.shut u c
          have q1 : ptag o (sh o u) ≤ I := q.1
          have q2 : lab o (sh o u).k > I + I - ptag o (sh o u) := q.2
          omega
  exact ⟨fun t e => (key t e).1,fun t e => (key t e).2.1,fun t e => (key t e).2.2⟩

/-- The second sweep at depth d: every old row rejects, then the new row starts the next depth. -/
theorem middle (ho : 2 ≤ o) (p : Ok o K d)
    (r : SweepG o k (put (K-d-1) (CT o K d)) (tm o (as o d)) (put (K-d-1) (CT o K d)) (tm o (as o d)) y) :
    Laws o (tm o (as o d)) (Row.mk (K-d-1) (CT o K d) id) ∧
      RunG o (K-d-1) (CT o K (d+1)) (tm o (cs o (d+1))) y := by
  have r' : SweepG o k (put (K-d-1) (CT o K d)) (tm o (as o d))
    (CT o K d ++ [Row.mk (K-d-1) (CT o K d) id]) (tm o (as o d)) y := r
  obtain ⟨x,s,g⟩ := sweep_split r'
  have e := shut_sweep ho p.shut s
  rw [CT_length] at e; subst e
  cases g with
  | reject z _ => exact (Phys.disjoint (t:=Row.mk (K-d-1) (CT o K d) id) ho rfl z).elim
  | invoke _ l _ g q => cases q; exact ⟨l,g⟩

/-- Whatever a call on the first descent returns is later than the first visit to height zero. -/
theorem result (ho : 2 ≤ o) (KO : K ≤ o) : ∀ {e d y}, K = d+1+e → Ok o K d →
    RunG o (e+1) (CT o K d) (tm o (cs o d)) y → tm o (exitTime o K) ≤ y := by
  intro e
  induction e with
  | zero =>
    intro d y eq p r
    cases r with
    | next s g =>
      have z := shut_sweep ho p.shut s
      rw [CT_length] at z; subst z
      cases g
      have : exitTime o K = as o d + 1 := by unfold exitTime; rw [show K-1 = d by omega]
      rw [this,tm,tm,← Nat.pow_mul,Nat.pow_succ]; exact Nat.le_refl _
  | succ e ih =>
    intro d y eq p r
    cases r with
    | next s g =>
      have z := shut_sweep ho p.shut s
      rw [CT_length] at z; subst z
      have he : e+1 = K-d-1 := by omega
      rw [he] at g
      have hk : K-d-1 = (K-d-2)+1 := by omega
      generalize hh : put (K-d-1) (CT o K d) = U at g
      rw [hk] at g
      cases g with
      | next s g =>
        subst hh
        obtain ⟨w,q⟩ := middle ho p s
        rw [← he] at q
        have ge := ih (by omega) (p.succ ho KO (by omega) w) q
        exact Nat.le_trans ge (progress ho g (Nat.le_trans (tm_two ho _) ge))

omit [Ladder] in
theorem last_or {r : Row} {C : Tab} (e : C ++ [r] = A ++ t::B) : t ∈ C ∨ (t = r ∧ A = C) := by
  induction A generalizing C with
  | nil => cases C with
    | nil => simp at e; exact .inr ⟨e.1.symm,rfl⟩
    | cons c C => simp at e; exact .inl (by rw [e.1]; exact .head _)
  | cons b A ih => cases C with
    | nil => simp at e
    | cons c C =>
      simp only [List.cons_append,List.cons.injEq] at e
      rcases ih e.2 with h|⟨h,g⟩
      · exact .inl (.tail _ h)
      · exact .inr ⟨h,by rw [e.1,g]⟩

def First (o K h : Nat) (T : Tab) (n d : Nat) : Prop :=
  d < K ∧ h = K-d ∧ T = CT o K d ∧ n = tm o (cs o d) ∧ Ok o K d
def Second (o K h : Nat) (T : Tab) (n d : Nat) : Prop :=
  d < K ∧ h = K-d-1 ∧ T = put (K-d-1) (CT o K d) ∧ n = tm o (as o d) ∧ Ok o K d

/-- Every started call is on the first descent, with known time and table, or is later. -/
theorem entries (ho : 2 ≤ o) (hK : 0 < K) (KO : K ≤ o) (r : Reach o K [] o h T n) :
    (∃ d, First o K h T n d) ∨ (∃ d, Second o K h T n d) ∨ tm o (exitTime o K) ≤ n := by
  induction r with
  | root => exact .inl ⟨0,hK,rfl,rfl,tm_zero.symm,.zero⟩
  | @next k _ _ _ _ s ih =>
    rcases ih with ⟨d,l,e,rfl,rfl,p⟩|⟨d,l,e,rfl,rfl,p⟩|q
    · have z := shut_sweep ho p.shut s
      rw [CT_length] at z
      have hk : k = K-d-1 := by omega
      subst hk
      exact .inr (.inl ⟨d,l,rfl,rfl,z,p⟩)
    · obtain ⟨w,g⟩ := middle ho p s
      rw [← e] at g
      exact .inr (.inr (result ho KO (by omega) (p.succ ho KO l w) g))
    · have ge := Nat.le_trans (tm_two ho _) q
      exact .inr (.inr (Nat.le_trans q (advance ho s ge ge)))
  | invoke _ eq s op w ih =>
    rcases ih with ⟨d,l,e,rfl,rfl,p⟩|⟨d,l,e,rfl,rfl,p⟩|q
    · exact (Phys.disjoint ho op (p.shut _ (by rw [eq]; simp))).elim
    · rcases last_or eq with b|⟨rfl,rfl⟩
      · exact (Phys.disjoint ho op (p.shut _ b)).elim
      · have z := shut_sweep ho p.shut s
        rw [CT_length] at z
        exact .inl ⟨d+1,by omega,by show K-d-1 = K-(d+1); omega,rfl,z,p.succ ho KO l w⟩
    · have ge := Nat.le_trans (tm_two ho _) q
      exact .inr (.inr (Nat.le_trans q (advance ho s ge ge)))
end
#print axioms entries
end BBZ.DOne.Port384.Spine
