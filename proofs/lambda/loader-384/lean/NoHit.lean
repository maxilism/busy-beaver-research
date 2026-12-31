-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
-- A self-made label of height at least 3 is never a counter of the cold path.
-- Holds for every ladder and every derivation of RunG, with no freshness hypothesis.
import AxTower
set_option autoImplicit false
namespace BBZ.DOne.ColdAttack
open Phys Driver
open Tow (E ep ep_pos ep_mono E_zero E_succ)

section
variable {o a z w n m e g h k q r x y : Nat} {T A : Tab} {t : Row}

/-- n = o^(o^s) and s = a + z modulo o^3. In use z counts the height-zero calls. -/
def Mark (o a z n : Nat) : Prop := ∃ c, n = o^(o^(a+z+o^3*c))

theorem Mark.zero (p : Mark o a z n) : Mark o a (z+1) (n^o) := by
  obtain ⟨c,rfl⟩ := p
  refine ⟨c,?_⟩
  rw [←Nat.pow_mul,←Nat.pow_succ]
  congr 2; omega

/-- A reject adds a multiple of o^3 to s. -/
theorem Mark.power (ha : 3 ≤ a) (p : Mark o a z m) (q : Mark o a w n) : Mark o a z (m^n) := by
  obtain ⟨c,rfl⟩ := p
  obtain ⟨d,rfl⟩ := q
  refine ⟨c+o^(a+w+o^3*d-3),?_⟩
  have e : o^3*o^(a+w+o^3*d-3) = o^(a+w+o^3*d) := by
    rw [←Nat.pow_add,show 3+(a+w+o^3*d-3) = a+w+o^3*d by omega]
  rw [←Nat.pow_mul,←Nat.pow_add,Nat.mul_add,e,Nat.add_assoc (a+z)]

theorem E_ge (ho : 2 ≤ o) (e : Nat) : o ≤ E o e := pow_ge ho (ep_pos ho e)

theorem E_up (ho : 2 ≤ o) (p : E o e ≤ n) : E o (e+1) ≤ n^n := by
  rw [E_succ]
  have q := E_ge ho e
  exact Nat.le_trans (Nat.pow_le_pow_left p _) (Nat.pow_le_pow_right (by omega) p)

theorem E_le (ho : 2 ≤ o) (p : E o e ≤ E o g) : e ≤ g := by
  refine Nat.le_of_not_lt fun l => ?_
  have := Nat.pow_lt_pow_right (show 1 < o by omega) (ep_mono ho l)
  unfold E at p; omega

/-- All stored heights are positive. -/
inductive Up : Tab → Prop where
  | mk {T : Tab} (pos : ∀ ⦃t : Row⦄, t ∈ T → 0 < t.k) (sub : ∀ ⦃t : Row⦄, t ∈ T → Up t.src) : Up T

theorem Up.pos (u : Up T) (b : t ∈ T) : 0 < t.k := by cases u with | mk p _ => exact p b
theorem Up.sub (u : Up T) (b : t ∈ T) : Up t.src := by cases u with | mk _ s => exact s b
theorem Up.empty : Up [] := by constructor <;> intro t b <;> cases b

theorem Up.grow (u : Up T) (l : 0 < k) : Up (put k T) := by
  constructor <;> intro t b <;> rcases List.mem_append.mp b with b|b
  · exact u.pos b
  · cases List.mem_singleton.mp b; exact l
  · exact u.sub b
  · cases List.mem_singleton.mp b; exact u

variable [Ladder]

theorem Up.ret (u : Up T) (b : t ∈ T) : Up (ret o n T t) := by
  unfold Phys.ret glue
  constructor <;> intro s c <;> rcases List.mem_append.mp c with c|c
  · exact (u.sub b).pos c
  · obtain ⟨v,d,rfl⟩ := List.mem_map.mp c; exact u.pos (t:=v) d
  · exact (u.sub b).sub c
  · obtain ⟨v,d,rfl⟩ := List.mem_map.mp c; exact u.sub (t:=v) d

omit [BBZ.DOne.Ladder] in
theorem put_ne : put k T ≠ [] := by simp [put]
theorem ret_ne (b : t ∈ T) : ret o n T t ≠ [] := by
  unfold Phys.ret glue
  cases T with
  | nil => cases b
  | cons s T => simp

/-- Height-zero calls are paid for by self-powers of the counter, two for one.
    A blocked head pays in its own sweep. An accepted head pays inside its child. -/
theorem count (ho : 2 ≤ o) (ha : 3 ≤ a) (r : RunG o h T n y) : ∀ {e z}, Mark o a z n → E o e ≤ n → T ≠ [] →
    (h = 0 → Mark o a (z+1) y ∧ E o e ≤ y) ∧
    (0 < h → Heads T → Up T → ∃ g d, 1 ≤ d ∧ d ≤ 2*g ∧ (Begins (Blocked o) T → d+1 ≤ 2*g) ∧
      Mark o a (z+d) y ∧ E o (e+g) ≤ y) := by
  induction r using RunG.rec
    (motive_2 := fun _ T n A m y _ => ∀ {e z w}, Heads T → Up T → (∀ t ∈ A, t ∈ T) →
      Mark o a w n → Mark o a z m → E o e ≤ m → 2 ≤ n →
      ∃ g d, d ≤ 2*g ∧ Mark o a (z+d) y ∧ E o (e+g) ≤ y ∧
        (m = n → A = T → T ≠ [] → d+1 ≤ 2*g ∧ (Begins (Blocked o) T → d+2 ≤ 2*g))) with
  | zero =>
    intro e z p q _
    have b := E_ge ho e
    exact ⟨fun _ => ⟨p.zero,Nat.le_trans q (pow_ge (by omega) (by omega))⟩,fun l => (Nat.lt_irrefl _ l).elim⟩
  | @next k T n m y _ _ ih ig =>
    intro e z p q ne
    refine ⟨fun l => by omega,fun _ hd up => ?_⟩
    have b := E_ge ho e
    obtain ⟨g,d,_,mk,big,first⟩ := ih hd up (fun _ i => i) p p q (by omega)
    obtain ⟨f1,f2⟩ := first rfl rfl ne
    have i := ig mk big put_ne
    cases k with
    | zero =>
      obtain ⟨mk',big'⟩ := i.1 rfl
      exact ⟨g,d+1,by omega,by omega,fun b => by have := f2 b; omega,by rw [←Nat.add_assoc]; exact mk',big'⟩
    | succ k =>
      obtain ⟨g',d',_,_,_,mk',big'⟩ := i.2 (by omega) (hd.grow _) (up.grow (by omega))
      exact ⟨g+g',d+d',by omega,by omega,fun b => by have := f2 b; omega,
        by rw [←Nat.add_assoc]; exact mk',by rw [←Nat.add_assoc]; exact big'⟩
  | done =>
    rename_i e z w _ _ _ _ p q _
    exact ⟨0,0,by omega,p,q,fun _ b ne => (ne b.symm).elim⟩
  | @reject k T n m t js y _ _ ih =>
    rename_i e z w hd up sub pn pm q hn
    have sub' : ∀ t ∈ js, t ∈ T := fun _ b => sub _ (.tail _ b)
    by_cases eq : m = n
    · subst eq
      obtain ⟨g,d,l,mk,big,_⟩ := ih hd up sub' pn (pm.power ha pn) (E_up ho q) hn
      exact ⟨g+1,d,by omega,mk,by rw [show e+(g+1) = e+1+g by omega]; exact big,
        fun _ _ _ => ⟨by omega,fun _ => by omega⟩⟩
    · have b := E_ge ho e
      obtain ⟨g,d,l,mk,big,_⟩ := ih hd up sub' pn (pm.power ha pn)
        (Nat.le_trans q (pow_ge (by omega) (by omega))) hn
      exact ⟨g,d,l,mk,big,fun c => (eq c).elim⟩
  | @invoke k T n m t js x y ok _ _ _ _ ir is =>
    rename_i e z w hd up sub pn pm q hn
    have mem := sub t (.head _)
    obtain ⟨g1,d1,_,l1,bl,mk1,b1⟩ := (ir pm q (ret_ne mem)).2 (up.pos mem) (hd.ret mem o n) (up.ret mem)
    obtain ⟨g2,d2,l2,mk2,b2,_⟩ := is hd up (fun _ b => sub _ (.tail _ b)) pn mk1 b1 hn
    refine ⟨g1+g2,d1+d2,by omega,by rw [←Nat.add_assoc]; exact mk2,by rw [←Nat.add_assoc]; exact b2,?_⟩
    intro _ eq _
    subst eq
    have := bl (coldHead hn ok hd.front.first)
    exact ⟨by omega,fun b => (disjoint ho ok b.first).elim⟩

theorem after (ho : 2 ≤ o) (ha : 3 ≤ a) (r : RunG o h T n y) (p : Mark o a z n) (q : E o e ≤ n)
    (ne : T ≠ []) (hd : Heads T) (up : 0 < h → Up T) :
    ∃ g d, d ≤ 2*g+1 ∧ Mark o a (z+d) y ∧ E o (e+g) ≤ y := by
  rcases Nat.eq_zero_or_pos h with l|l
  · obtain ⟨b,c⟩ := (count ho ha r p q ne).1 l; exact ⟨0,1,by omega,b,c⟩
  · obtain ⟨g,d,_,b,_,c,i⟩ := (count ho ha r p q ne).2 l hd (up l); exact ⟨g,d,by omega,c,i⟩

omit [BBZ.DOne.Ladder] in
theorem mark_two : Mark o (1+o) 0 ((o^o)^(o^o)) :=
  ⟨0,by rw [←Nat.pow_mul,Nat.mul_zero,Nat.add_zero,Nat.pow_add,Nat.pow_one]⟩

/-- A label of height at least 3, made by the round from the empty table at counter o. -/
theorem label_mark (ho : 3 ≤ o) (r : RunG o (k+3) [] o y) :
    ∃ g d, 1 ≤ d ∧ d+2 ≤ 2*g ∧ Mark o (1+o) d y ∧ E o g ≤ y := by
  have h2 : 2 ≤ o := by omega
  have ha : 3 ≤ 1+o := by omega
  let t := Row.mk (k+2) [] id
  have mt : t ∈ [t] := .head _
  have hd : Heads [t] := Heads.start (k+2)
  have up : Up [t] := Up.empty.grow (k:=k+2) (by omega)
  cases r with
  | next s r =>
  cases s
  cases r with
  | next s last =>
  change SweepG o (k+1) [t] o [t] o _ at s
  cases s with
  | reject b _ => exact (disjoint (t:=t) h2 rfl b).elim
  | invoke ok _ _ c s =>
  cases s
  let v := t.shift (prename o o (sh o t) (lab o (lev o t.k)))
  have bv : Blocked o v := (coldHead (A:=[]) h2 ok rfl).first
  have hv : Heads [v] := hd.ret mt o o
  have uv : Up [v] := up.ret (o:=o) (n:=o) mt
  change RunG o (k+2) [v] o _ at c
  cases c with
  | next s c =>
  cases s with
  | invoke b _ _ _ _ => exact (disjoint h2 b bv).elim
  | reject _ s =>
  cases s
  let t' := Row.mk (k+1) [v] id
  have mt' : t' ∈ [v,t'] := .tail _ (.head _)
  have hw : Heads [v,t'] := hv.grow (k+1)
  have uw : Up [v,t'] := uv.grow (k:=k+1) (by omega)
  change RunG o (k+1) [v,t'] (o^o) _ at c
  cases c with
  | next s c =>
  cases s with
  | invoke b _ _ _ _ => exact (disjoint h2 b bv).elim
  | reject _ s =>
  cases s with
  | reject b _ => exact (disjoint (t:=t') h2 rfl b).elim
  | invoke _ _ _ i s =>
  cases s
  have start : E o 2 ≤ (o^o)^(o^o) := by rw [E_succ,E_succ,E_zero]; exact Nat.le_refl _
  obtain ⟨g1,d1,a1,b1,_,m1,e1⟩ := (count h2 ha i mark_two start (ret_ne mt')).2
    (by change 0 < k+1; omega) (hw.ret mt' _ _) (uw.ret mt')
  obtain ⟨g2,d2,b2,m2,e2⟩ := after h2 ha c m1 e1 put_ne (hw.grow k) (fun l => uw.grow l)
  obtain ⟨g3,d3,b3,m3,e3⟩ := after h2 ha last m2 e2 put_ne (hd.grow _) (fun l => up.grow l)
  exact ⟨2+g1+g2+g3,0+d1+d2+d3,by omega,by omega,m3,e3⟩

/-- The counter after r rejects at counter n. -/
def rej (n : Nat) : Nat → Nat
  | 0 => n
  | r+1 => (rej n r)^n

omit [BBZ.DOne.Ladder] in
theorem rej_eq (n r : Nat) : rej n r = n^(n^r) := by
  induction r with
  | zero => rw [rej,Nat.pow_zero,Nat.pow_one]
  | succ r ih => rw [rej,ih,←Nat.pow_mul,Nat.pow_succ]

/-- Counters of the cold path from its second stage on. Stage p sweeps 2^p-1 blocked rows twice. -/
inductive ColdCounter (o : Nat) : Nat → Nat → Prop where
  | base : ColdCounter o 0 ((o^o)^(o^o))
  | step {q n r : Nat} : ColdCounter o q n → r ≤ n → ColdCounter o (q+1) (rej n r)

omit [BBZ.DOne.Ladder] in
theorem ColdCounter.mark (ho : 3 ≤ o) (c : ColdCounter o q n) : Mark o (1+o) 0 n ∧ n ≤ E o (2+2*q) := by
  have h2 : 2 ≤ o := by omega
  induction c with
  | base => exact ⟨mark_two,by rw [Nat.mul_zero,Nat.add_zero,E_succ,E_succ,E_zero]; exact Nat.le_refl _⟩
  | @step q n r _ le ih =>
    obtain ⟨p,b⟩ := ih
    constructor
    · clear le
      induction r with
      | zero => exact p
      | succ r ir => exact ir.power (by omega) p
    · rw [rej_eq,show 2+2*(q+1) = 2+2*q+1+1 by omega,E_succ,E_succ]
      have ge := E_ge h2 (2+2*q)
      generalize E o (2+2*q) = M at b ge ⊢
      have pos : 0 < M := by omega
      rw [←Nat.pow_mul]
      calc
        n^(n^r) ≤ M^(n^r) := Nat.pow_le_pow_left b _
        _ ≤ M^(M*M^M) := Nat.pow_le_pow_right pos (by
          calc
            n^r ≤ M^r := Nat.pow_le_pow_left b _
            _ ≤ M^M := Nat.pow_le_pow_right pos (Nat.le_trans le b)
            _ ≤ M*M^M := Nat.le_mul_of_pos_left _ pos)

omit [BBZ.DOne.Ladder] in
private theorem pinj (ho : 2 ≤ o) (h : o^x = o^y) : x = y := by
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right ho l) h).elim
  · exact l
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right ho l) h.symm).elim

/-- For o ≥ 3 and q + 2 ≤ 2o, a cold counter at index q cannot be a label of height 3 or more. -/
theorem no_hit (ho : 3 ≤ o) (r : RunG o (k+3) [] o y) (c : ColdCounter o q y) (l : q+2 ≤ 2*o) : False := by
  have h2 : 2 ≤ o := by omega
  obtain ⟨g,d,one,le,⟨i,hi⟩,big⟩ := label_mark ho r
  obtain ⟨⟨j,hj⟩,small⟩ := c.mark ho
  have gs := E_le h2 (Nat.le_trans big small)
  have eq := pinj h2 (pinj h2 (hi.symm.trans hj))
  have ij : i < j := by
    refine Nat.lt_of_not_ge fun b => ?_
    have := Nat.mul_le_mul_left (o^3) b
    omega
  have s := Nat.mul_le_mul_left (o^3) (show i+1 ≤ j from ij)
  rw [Nat.mul_add,Nat.mul_one] at s
  have cube : 9*o ≤ o^3 := by
    rw [show o^3 = o*o*o by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]]
    exact Nat.mul_le_mul_right o (Nat.mul_le_mul ho ho)
  omega

/-- Height 2 by itself: the label is o^(o^3). -/
theorem label_two (ho : 2 ≤ o) (r : RunG o 2 [] o y) : y = o^(o^3) := by
  let t := Row.mk 1 [] id
  cases r with
  | next s r =>
  cases s
  cases r with
  | next s last =>
  change SweepG o 0 [t] o [t] o _ at s
  cases s with
  | reject b _ => exact (disjoint (t:=t) ho rfl b).elim
  | invoke ok _ _ c s =>
  cases s
  have bv := (coldHead (A:=[]) ho ok rfl).first
  change RunG o 1 [t.shift (prename o o (sh o t) (lab o (lev o t.k)))] o _ at c
  cases c with
  | next s c =>
  cases s with
  | invoke b _ _ _ _ => exact (disjoint ho b bv).elim
  | reject _ s =>
  cases s
  cases c
  cases last
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.pow_succ,Nat.pow_succ,Nat.pow_one,Nat.mul_assoc]
end

#print axioms count
#print axioms no_hit
#print axioms label_two
end BBZ.DOne.ColdAttack
