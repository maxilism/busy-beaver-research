-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import Relabel
set_option autoImplicit false
namespace BBZ.DOne.Port384.Auxiliary
open Phys
open Udigit (tm)
variable {L M : Ladder} {o h x y n : Nat} {t u s r : Row} {T U A B : Tab}

structure Valid (L : Ladder) (o : Nat) (t : Row) : Prop where
  pos : 0 < t.k
  small : t.k < o
  sub : ∀ s ∈ t.src, s.k < o ∧ (2 ≤ s.k → High o (tag L o s) ∧ High o (t.f (tag L o s)))

theorem valid_pair (p : Match L M o) (a : Aligned L M o t u) (v : Sync L M o t.src u.src) :
    Valid L o t ∧ Valid M o u := by
  have z := a.eq
  have pos := a.pos
  have small := a.small
  constructor
  · refine ⟨pos,small,?_⟩
    intro s m
    obtain ⟨r,_,b⟩ := v.exists_right m
    refine ⟨b.small,fun k => ?_⟩
    have e := (b.high p k).1
    exact ⟨e,(a.map.high _ e).1⟩
  · refine ⟨by omega,by omega,?_⟩
    intro r m
    obtain ⟨s,_,b⟩ := v.exists_left m
    have e := b.eq
    have sk := b.small
    refine ⟨by omega,fun k => ?_⟩
    obtain ⟨l,q⟩ := b.high p (by omega)
    obtain ⟨l',q'⟩ := a.map.high _ l
    rw [←q,←q']
    exact ⟨l,l'⟩

theorem outcome (p : Tier L o) (v : Valid L o t) (x n : Nat) :
    step L o n t x = (if x < hl L o t.k then x else n*x) ∨
    (tm o 3 ≤ x ∧ High o (step L o n t x)) := by
  rcases @prename_spec L o n (sh o t) (hl L o t.k) x with ⟨_,q⟩|⟨s,m,b,c⟩
  · exact .inl q
  · rw [sh_src,shade_map] at m
    obtain ⟨s,m0,rfl⟩ := List.mem_map.mp m
    have hi := test_above p v.small (v.sub s m0).1 b
    obtain ⟨q,w⟩ := (v.sub s m0).2 (by have := v.pos;omega)
    exact .inr ⟨Nat.le_trans w.1 b.1,by unfold step;rw [c];exact q⟩

theorem keep_small (ho : 2 ≤ o) (p : Tier L o) (v : Valid L o t) (n : Nat)
    (l : x ≤ hl L o 1) :
    step L o n t x = (if x < hl L o t.k then x else n*x) := by
  rcases outcome p v x n with q|⟨q,_⟩
  · exact q
  have a : 0 < hl L o 1 := @Ladder.pos L o _ ho
  have := p.gap
  omega

theorem stays_shut (p : Tier L o) (v : Valid L o t) (hn : 2 ≤ n) (l : 2 * hl L o 1 ≤ x) :
    2 * hl L o 1 ≤ step L o n t x := by
  rcases outcome p v x n with q|⟨_,q⟩
  · rw [q]
    split
    · exact l
    · exact Nat.le_trans l (Nat.le_mul_of_pos_left _ (by omega))
  · exact Nat.le_trans p.gap q.1

theorem step_low (p : Match L M o) (a : Aligned L M o t u) (v : Sync L M o t.src u.src)
    (hn : 2 ≤ n) (h : LowPair L M o x y) : LowPair L M o (step L o n t x) (step M o n u y) := by
  obtain ⟨l,r⟩ := valid_pair p a v
  rcases h with ⟨rfl,rfl⟩|⟨b,c⟩
  · have ho : 2 ≤ o := by have := p.ho; omega
    rw [keep_small ho p.left l n (Nat.le_refl _),keep_small ho p.right r n (Nat.le_refl _)]
    have eq := a.eq
    have tk := a.pos
    rcases Nat.eq_or_lt_of_le tk with e|e
    · rw [←eq,←e,ite_eq_right (Nat.lt_irrefl _),ite_eq_right (Nat.lt_irrefl _)]
      exact .inr ⟨Nat.mul_le_mul_right _ hn,Nat.mul_le_mul_right _ hn⟩
    · have x1 : hl L o 1 < hl L o t.k := @Good.mono L o o p.left.ord _ _ e l.small
      have y1 : hl M o 1 < hl M o u.k := @Good.mono M o o p.right.ord _ _ (by omega) r.small
      rw [ite_eq_left x1,ite_eq_left y1]; exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨stays_shut p.left l hn b,stays_shut p.right r hn c⟩

theorem step_eq (p : Match L M o) (a : Aligned L M o t u) (v : Sync L M o t.src u.src)
    (d : Floor L o t) (n : Nat) (hx : High o x) :
    step L o n t x = step M o n u x := by
  have init : (if x < hl L o t.k then x else n*x) = (if x < hl M o u.k then x else n*x) := by
    have e := a.eq
    have pos := a.pos
    by_cases l : 2 ≤ t.k
    · rw [p.eq _ l a.small,e]
    · have b := p.left.gap
      have c := p.right.gap
      have h := hx.1
      rw [show t.k = 1 by omega,show u.k = 1 by omega,
        ite_eq_right (by omega : ¬x < hl L o 1),ite_eq_right (by omega : ¬x < hl M o 1)]
  unfold step prename
  rw [sh_src,sh_src,shade_map,shade_map,List.foldl_map,List.foldl_map,init]
  suffices same : ∀ A B, Sync L M o A B → (∀ s ∈ A, s ∈ t.src) → ∀ z,
      A.foldl (fun y s => if @pmatch L o (sh o t) (hl L o t.k) x (sh o s) then @ptag L o (sh o s) else y) z =
      B.foldl (fun y s => if @pmatch M o (sh o u) (hl M o u.k) x (sh o s) then @ptag M o (sh o s) else y) z
    from same _ _ v (fun _ m => m) _
  intro A B ab
  induction ab with
  | nil => intro _ _; rfl
  | @cons s r _ _ b _ _ _ ih =>
    intro sub z
    have m := sub s (.head _)
    have q := tests p a b d m hx
    unfold test at q
    rw [List.foldl_cons,List.foldl_cons,ih (fun s h => sub s (.tail _ h))]
    congr 1
    by_cases h : @pmatch L o (sh o t) (hl L o t.k) x (sh o s)
    · have l := test_above p.left a.small b.small h
      rw [ite_eq_left h,ite_eq_left (q.mp h)]
      exact (b.high p (by have := a.pos;omega)).2
    · rw [ite_eq_right h,ite_eq_right (fun z => h (q.mpr z))]

theorem step_high (p : Tier L o) (v : Valid L o t) (hn : 2 ≤ n) (pn : ∃ a, n = o^a)
    (hx : High o x) : High o (step L o n t x) := by
  rcases outcome p v x n with q|⟨_,q⟩
  · rw [q];split
    · exact hx
    · refine ⟨Nat.le_trans hx.1 (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
      obtain ⟨a,rfl⟩ := pn
      obtain ⟨b,rfl⟩ := hx.2
      exact ⟨a+b,(Nat.pow_add _ _ _).symm⟩
  · exact q

theorem Sync.ret (ctx : Sync L M o T U) (p : Match L M o) (a : Aligned L M o t u)
    (v : Sync L M o t.src u.src) (d : Floor L o t) (hn : 2 ≤ n) (pn : ∃ a, n = o^a) :
    Sync L M o (@Phys.ret L o n T t) (@Phys.ret M o n U u) :=
  v.append (ctx.shift (fun _ _ z => step_low p a v hn z)
    (fun _ hx => ⟨step_high p.left (valid_pair p a v).1 hn pn hx,step_eq p a v d n hx⟩))

end BBZ.DOne.Port384.Auxiliary
