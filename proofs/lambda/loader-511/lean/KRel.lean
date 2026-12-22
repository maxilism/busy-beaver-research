-- maxilism | CC BY 4.0
import KNat
import FFull

/-! A measured copy of hzyhhzy's calculus `Close`, and an explicit threshold. `Der K d Γ` says that Γ has a refutation of
    weight d and width K. The weight is a maximum over branches. Relativisation to N follows FFull.lean. -/
set_option autoImplicit false

namespace FiniteTypes
open Lev BBZ.Free
/-- Formula and context fit below the width K. -/
def Fit (K : Nat) {g : Ctx} (a : Form g) : Prop := rank a < K ∧ high g < K
instance (K : Nat) {g : Ctx} (a : Form g) : Decidable (Fit K a) := by unfold Fit; infer_instance

inductive Der (K : Nat) : Nat → {g : Ctx} → Hyps g → Prop where
  | clash {g : Ctx} {Γ : Hyps g} (a : Form g) : a ∈ Γ → a.neg ∈ Γ → Der K 0 Γ
  | arithmetic {g : Ctx} {Γ : Hyps g} :
      (∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) →
        (∀ a, (Form.ar a).neg ∈ Γ → ¬ a v) → False) → Der K 0 Γ
  | thin {g : Ctx} {Γ Δ : Hyps g} {d d' : Nat} : d ≤ d' → (∀ a, a ∈ Δ → a ∈ Γ) → Der K d Δ → Der K d' Γ
  | cut {g : Ctx} {Γ : Hyps g} {d d' : Nat} (a : Form g) : Fit K a →
      Der K d (a::Γ) → Der K d' (a.neg::Γ) → Der K (max d d'+1) Γ
  | dn {g : Ctx} {Γ : Hyps g} {d : Nat} {a : Form g} : Fit K a → a.neg.neg ∈ Γ →
      Der K d (a::Γ) → Der K (d+1) Γ
  | pair {g : Ctx} {Γ : Hyps g} {d : Nat} {a b : Form g} :
      a.conj b ∈ Γ → Der K d (a::b::Γ) → Der K d Γ
  | branch {g : Ctx} {Γ : Hyps g} {d d' : Nat} {a b : Form g} : Fit K a → Fit K b →
      (a.conj b).neg ∈ Γ → Der K d (a.neg::Γ) → Der K d' (b.neg::Γ) → Der K (max d (d'+1)+1) Γ
  | fresh {g : Ctx} {k : Lev} {Γ : Hyps g} {d : Nat} {a : Form (k::g)} :
      Form.ex k a ∈ Γ → Der K d (a::more k Γ) → Der K d Γ
  | useAt {g : Ctx} {k : Lev} {Γ : Hyps g} {d : Nat} {a : Form (k::g)} (x : V g k) : Fit K (a.atV x) →
      (Form.ex k a).neg ∈ Γ → Der K d ((a.atV x).neg::Γ) → Der K (d+1) Γ
  | nonempty {g : Ctx} {Γ : Hyps g} {d : Nat} (k : Lev) : Der K d (more k Γ) → Der K (d+1) Γ
  | number {g : Ctx} {Γ : Hyps g} {d : Nat} (b : Cap g) (a : Numeric (n::g)) :
      Total b a → Der K d (Form.ar a::more n Γ) → Der K (max d (depth b)+depth b+1) Γ
  | replace {g : Ctx} {Γ : Hyps g} {d : Nat} (a : Form (n::g)) (x y : VN g) :
      eqF x y ∈ Γ → a.atV x ∈ Γ → Der K d (a.atV y::Γ) → Der K d Γ
  | zero {g : Ctx} {Γ : Hyps g} {d : Nat} : Der K d (zeroF .z::more n Γ) → Der K (d+1) Γ
  | succ {g : Ctx} {Γ : Hyps g} {d : Nat} (x : VN g) :
      Der K d (succF (.s x) .z::more n Γ) → Der K (d+2) Γ
  | pred {g : Ctx} {Γ : Hyps g} {d : Nat} (x : VN g) :
      Der K d (predF x::more n Γ) → Der K (d+1) Γ
  | induction {g : Ctx} {Γ : Hyps g} {d d' : Nat} (a : Form (n::g)) (x : VN g) : Fit K a →
      (a.atV x).neg ∈ Γ → Der K d (zeroF .z::a.neg::more n Γ) →
      Der K d' (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ)) →
      Der K (max (d+5) (d'+7)) Γ
  | collect {g : Ctx} {k : Lev} {Γ : Hyps g} {d : Nat} (a : Form (k::g)) : rank a < K → high (pwr k::g) < K →
      Der K d (setDef a::more (pwr k) Γ) → Der K (max d (typeSlot k)+1) Γ

theorem Der.mono {K d d' : Nat} {g : Ctx} {Γ : Hyps g} (p : Der K d Γ) (l : d ≤ d') : Der K d' Γ :=
  p.thin l (fun _ h => h)

/-- Nothing is lost: forgetting the measure gives hzyhhzy's calculus. -/
theorem Der.close {K d : Nat} {g : Ctx} {Γ : Hyps g} (p : Der K d Γ) : Close Γ := by
  induction p with
  | clash a i j => exact .clash a i j
  | arithmetic h => exact .arithmetic h
  | thin _ s _ u => exact .thin s u
  | cut a _ _ _ u v => exact .cut a u v
  | dn _ i _ u => exact .dn i u
  | pair i _ u => exact .pair i u
  | branch _ _ i _ _ u v => exact .branch i u v
  | fresh i _ u => exact .fresh i u
  | useAt x _ i _ u => exact .useAt x i u
  | nonempty k _ u => exact .nonempty k u
  | number b a t _ u => exact .number b a t u
  | replace a x y i j _ u => exact .replace a x y i j u
  | zero _ u => exact .zero u
  | succ x _ u => exact .succ x u
  | pred x _ u => exact .pred x u
  | induction a x _ i _ _ u v => exact .induction a x i u v
  | collect a _ _ _ u => exact .collect a u

theorem Fit.up {K K' : Nat} {g : Ctx} {a : Form g} (h : Fit K a) (l : K ≤ K') : Fit K' a :=
  ⟨Nat.lt_of_lt_of_le h.1 l,Nat.lt_of_lt_of_le h.2 l⟩
theorem Der.wider {K K' d : Nat} {g : Ctx} {Γ : Hyps g} (p : Der K d Γ) (l : K ≤ K') : Der K' d Γ := by
  induction p with
  | clash a i j => exact .clash a i j
  | arithmetic h => exact .arithmetic h
  | thin e s _ u => exact .thin e s u
  | cut a f _ _ u v => exact .cut a (f.up l) u v
  | dn f i _ u => exact .dn (f.up l) i u
  | pair i _ u => exact .pair i u
  | branch f f' i _ _ u v => exact .branch (f.up l) (f'.up l) i u v
  | fresh i _ u => exact .fresh i u
  | useAt x f i _ u => exact .useAt x (f.up l) i u
  | nonempty k _ u => exact .nonempty k u
  | number b a t _ u => exact .number b a t u
  | replace a x y i j _ u => exact .replace a x y i j u
  | zero _ u => exact .zero u
  | succ x _ u => exact .succ x u
  | pred x _ u => exact .pred x u
  | induction a x f i _ _ u v => exact .induction a x (f.up l) i u v
  | collect a f f' _ u => exact .collect a (Nat.lt_of_lt_of_le f l) (Nat.lt_of_lt_of_le f' l) u

/-- Every refutation has a weight and a width. -/
theorem Close.der {g : Ctx} {Γ : Hyps g} (p : Close Γ) : ∃ K d, Der K d Γ := by
  have two : ∀ {g : Ctx} (a : Form g) (K : Nat), Fit (K+rank a+high g+1) a := by
    intro g a K; constructor <;> omega
  induction p with
  | clash a i j => exact ⟨0,_,.clash a i j⟩
  | arithmetic h => exact ⟨0,_,.arithmetic h⟩
  | thin s _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.thin (Nat.le_refl d) s u⟩
  | cut a _ _ u v =>
    obtain ⟨K,d,u⟩ := u; obtain ⟨K',d',v⟩ := v
    exact ⟨_,_,.cut a (two a (K+K')) (u.wider (by omega)) (v.wider (by omega))⟩
  | @dn _ _ a i _ u => obtain ⟨K,d,u⟩ := u; exact ⟨_,_,.dn (two a K) i (u.wider (by omega))⟩
  | pair i _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.pair i u⟩
  | @branch _ _ a b i _ _ u v =>
    obtain ⟨K,d,u⟩ := u; obtain ⟨K',d',v⟩ := v
    exact ⟨_,_,.branch ((two a (K+K'+rank b)).up (Nat.le_refl _)) ((two b (K+K'+rank a)).up (by omega)) i
      (u.wider (by omega)) (v.wider (by omega))⟩
  | fresh i _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.fresh i u⟩
  | @useAt _ _ _ a x i _ u => obtain ⟨K,d,u⟩ := u; exact ⟨_,_,.useAt x (two (a.atV x) K) i (u.wider (by omega))⟩
  | nonempty k _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.nonempty k u⟩
  | number b a t _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.number b a t u⟩
  | replace a x y i j _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.replace a x y i j u⟩
  | zero _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.zero u⟩
  | succ x _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.succ x u⟩
  | pred x _ u => obtain ⟨K,d,u⟩ := u; exact ⟨K,_,.pred x u⟩
  | induction a x i _ _ u v =>
    obtain ⟨K,d,u⟩ := u; obtain ⟨K',d',v⟩ := v
    exact ⟨_,_,.induction a x (two a (K+K')) i (u.wider (by omega)) (v.wider (by omega))⟩
  | @collect g k _ a _ u =>
    obtain ⟨K,d,u⟩ := u
    exact ⟨K+rank a+high (pwr k::g)+1,_,.collect a (by omega) (by omega) (u.wider (by omega))⟩
end FiniteTypes

namespace BBZ.Free
noncomputable section
open FiniteTypes FiniteTypes.Lev
variable {q c d K : Nat} {k : Lev} {g b : Ctx} {W Y Z : World q c}
variable {e : Env q c g} {A C : Form g} {Γ Δ : Hyps g}

theorem rank_rel (A : Form g) : rank (rel A) ≤ rank A + 3 := by
  induction A with
  | ar => exact Nat.zero_le _
  | mem => exact Nat.zero_le _
  | neg _ ih => simp only [rel,rank]; omega
  | conj _ _ ia ib => simp only [rel,rank]; omega
  | ex k _ ih =>
    cases k with
    | n => simp only [rel,rank,rank_isN]; omega
    | pwr k => simp only [rel,rank]; omega

/-- All number variables name elements of N. -/
def AllN (W : World q c) (e : Env q c g) : Prop := ∀ x : VN g, N W (e x)
/-- All assertions of the branch hold after relativisation. -/
def RelAll (Γ : Hyps g) (W : World q c) (e : Env q c g) : Prop := ∀ a ∈ Γ, Sat (rel a) W e

theorem AllN.incl (h : AllN W e) (i : Incl W Y) : AllN Y e := fun x => (h x).incl i
theorem AllN.num (h : AllN W e) {a : Nat} (t : N W a) : AllN W (en e a) := by
  intro x
  cases x with
  | z => exact t
  | s x => exact h x
theorem AllN.set (h : AllN W e) (X : Nm q c (pwr k)) : AllN W (push e X) := by
  intro x
  cases x with
  | s x => exact h x
theorem RelAll.incl (h : RelAll Γ W e) (i : Incl W Y) : RelAll Γ Y e := fun a m => (h a m).incl i
theorem RelAll.add (h : RelAll Γ W e) (s : Sat (rel A) W e) : RelAll (A::Γ) W e := by
  intro a m
  rcases List.mem_cons.mp m with rfl|m
  · exact s
  · exact h a m
theorem RelAll.push (h : RelAll Γ W e) (v : Nm q c k) : RelAll (more k Γ) W (BBZ.Free.push e v) := by
  intro a m
  obtain ⟨b,m',rfl⟩ := List.mem_map.mp m
  rw [Form.up,rel_ren]
  exact (sat_up (rel b) v).mpr (h b m')

theorem Der.sound (p : Der K d Γ) : ∀ {q c : Nat} (W : World q c) (e : Env q c g),
    K+8 ≤ c → 10 < c → 18+d < W.h → Wf W e → AllN W e → RelAll Γ W e → False := by
  induction p with
  | clash a i j =>
    intro q c W e hk hc hh wf hn t
    exact Sat.conflict (t _ j) (t _ i)
  | arithmetic h =>
    intro q c W e hk hc hh wf hn t
    exact h (nums e) (fun a i => t _ i) (fun a i => Sat.conflict (t _ i))
  | thin l s _ u =>
    intro q c W e hk hc hh wf hn t
    exact u W e hk hc (by omega) wf hn (fun a i => t a (s a i))
  | cut a f _ _ u v =>
    intro q c W e hk hc hh wf hn t
    have r := rank_rel a
    obtain ⟨Z,z,lz,s|s⟩ := W.em (rel a) e (by omega) (by have := f.1; omega) (by have := f.2; omega) wf
    · exact u Z e hk hc (by omega) (wf.incl z) (hn.incl z) ((t.incl z).add s)
    · exact v Z e hk hc (by omega) (wf.incl z) (hn.incl z) ((t.incl z).add (A:=.neg a) s)
  | @dn _ _ _ a f i _ u =>
    intro q c W e hk hc hh wf hn t
    have r := rank_rel a
    obtain ⟨Z,z,lz,s⟩ := W.dn (A:=rel a) (t _ i) (by omega) (by have := f.1; omega) (by have := f.2; omega) wf
    exact u Z e hk hc (by omega) (wf.incl z) (hn.incl z) ((t.incl z).add s)
  | @pair _ _ _ a b i _ u =>
    intro q c W e hk hc hh wf hn t
    exact u W e hk hc hh wf hn ((t.add (A:=b) (t _ i).2).add (A:=a) (t _ i).1)
  | @branch _ _ _ _ a b f f' i _ _ u v =>
    intro q c W e hk hc hh wf hn t
    have r := rank_rel a
    have r' := rank_rel b
    obtain ⟨Z,z,lz,s|s⟩ := W.em (rel a) e (by omega) (by have := f.1; omega) (by have := f.2; omega) wf
    · obtain ⟨Y,y,ly,s'|s'⟩ := Z.em (rel b) e (by omega) (by have := f'.1; omega) (by have := f'.2; omega) (wf.incl z)
      · exact Sat.conflict (A:=.conj (rel a) (rel b)) (((t _ i).incl z).incl y) ⟨s.incl y,s'⟩
      · have j := z.trans y
        exact v Y e hk hc (by omega) (wf.incl j) (hn.incl j) ((t.incl j).add (A:=.neg b) s')
    · exact u Z e hk hc (by omega) (wf.incl z) (hn.incl z) ((t.incl z).add (A:=.neg a) s)
  | @fresh g k Γ d a i _ u =>
    intro q c W e hk hc hh wf hn t
    cases k with
    | n =>
      obtain ⟨v,gv,nv,s⟩ := t _ i
      exact u W (push e v) hk hc hh (wf.push gv) (hn.num ((sat_isN (g:=n::g) .z).mp nv)) ((t.push _).add s)
    | pwr k =>
      obtain ⟨v,gv,s⟩ := t _ i
      exact u W (push e v) hk hc hh (wf.push gv) (hn.set _) ((t.push _).add s)
  | @useAt g k Γ d a x f i _ u =>
    intro q c W e hk hc hh wf hn t
    have r := rank_rel (a.atV x)
    have eq : rel (a.atV x) = (rel a).atV x := rel_ren _ _
    obtain ⟨Z,z,lz,s|s⟩ := W.em (rel (a.atV x)) e (by omega) (by have := f.1; omega) (by have := f.2; omega) wf
    · rw [eq] at s
      have s' := (sat_atV (rel a) x).mp s
      have no := (t _ i).incl z
      cases k with
      | n =>
        exact Sat.conflict (A:=.ex n (.conj (isN .z) (rel a))) no
          ⟨e x,(wf.incl z) x,(sat_isN (g:=n::g) .z).mpr ((hn.incl z) x),s'⟩
      | pwr k => exact Sat.conflict (A:=.ex (pwr k) (rel a)) no ⟨e x,(wf.incl z) x,s'⟩
    · exact u Z e hk hc (by omega) (wf.incl z) (hn.incl z) ((t.incl z).add (A:=.neg (a.atV x)) s)
  | @nonempty g Γ d k _ u =>
    intro q c W e hk hc hh wf hn t
    cases k with
    | n =>
      obtain ⟨Z,z,lz,s|s⟩ := W.emN (a:=0) (Nat.zero_le _) hc (by omega)
      · exact u Z (en e (0:Nat)) hk hc (by omega) ((wf.incl z).push (k:=n) (v:=(0:Nat)) (Nat.zero_le _))
          ((hn.incl z).num s) ((t.incl z).push (k:=n) _)
      · exact natZero s hc (by omega)
    | pwr k => exact u W (push e (k:=pwr k) none) hk hc (by omega) (wf.push (k:=pwr k) (v:=none) trivial) (hn.set _) (t.push _)
  | @number g Γ d r a tot _ u =>
    intro q c W e hk hc hh wf hn t
    obtain ⟨i,le,sa⟩ := tot (nums e)
    obtain ⟨Y,y,ly,by'⟩ := payMax r (nums e) W (fun x => wf x) (by omega)
    obtain ⟨Z,z,lz,s|s⟩ := Y.emN (a:=i) (Nat.le_trans le by') hc (by omega)
    · have j := y.trans z
      have gi : i ≤ Z.x := Nat.le_trans (Nat.le_trans le by') z.le
      refine u Z (en e i) hk hc (by omega) ((wf.incl j).push (k:=n) (v:=(i:Nat)) gi) ((hn.incl j).num s)
        (((t.incl j).push (k:=n) _).add ?_)
      change a (nums (en e i))
      rw [num_assign]; exact sa
    · have j := y.trans z
      exact natCap r (nums e) (fun x => (hn.incl j) x) (fun x => (wf.incl j) x)
        (Nat.le_trans (Nat.le_trans le by') z.le) le s hc (by omega)
  | @replace g Γ d a x y i j _ u =>
    intro q c W e hk hc hh wf hn t
    refine u W e hk hc hh wf hn (t.add ?_)
    have eq : e x = e y := t _ i
    have s := t _ j
    rw [Form.atV,rel_ren] at s ⊢
    have s' := (sat_atV (rel a) x).mp s
    rw [eq] at s'
    exact (sat_atV (rel a) y).mpr s'
  | @zero g Γ d _ u =>
    intro q c W e hk hc hh wf hn t
    obtain ⟨Z,z,lz,s|s⟩ := W.emN (a:=0) (Nat.zero_le _) hc (by omega)
    · exact u Z (en e (0:Nat)) hk hc (by omega) ((wf.incl z).push (k:=n) (v:=(0:Nat)) (Nat.zero_le _))
        ((hn.incl z).num s) (((t.incl z).push (k:=n) _).add (A:=zeroF .z) (show (0:Nat) = 0 from rfl))
    · exact natZero s hc (by omega)
  | @succ g Γ d x _ u =>
    intro q c W e hk hc hh wf hn t
    obtain ⟨Y,y,ly,by'⟩ := W.raise (by omega)
    have lx : nums e x ≤ W.x := wf x
    have l1 : nums e x + 1 ≤ Y.x := Nat.le_trans (Nat.succ_le_succ lx) (Nat.le_trans Nat.lt_two_pow_self by')
    obtain ⟨Z,z,lz,s|s⟩ := Y.emN (a:=nums e x+1) l1 hc (by omega)
    · have j := y.trans z
      exact u Z (en e (nums e x+1)) hk hc (by omega) ((wf.incl j).push (k:=n) (v:=(nums e x+1:Nat)) (Nat.le_trans l1 z.le))
        ((hn.incl j).num s) (((t.incl j).push (k:=n) _).add (A:=succF (.s x) .z) (show nums e x+1 = nums e x+1 from rfl))
    · exact natSucc (a:=nums e x) ((hn.incl (y.trans z)) x) s (Nat.le_trans l1 z.le) hc (by omega)
  | @pred g Γ d x _ u =>
    intro q c W e hk hc hh wf hn t
    have lx : nums e x ≤ W.x := wf x
    obtain ⟨Z,z,lz,s|s⟩ := W.emN (a:=nums e x-1) (by omega) hc (by omega)
    · have l1 := z.le
      exact u Z (en e (nums e x-1)) hk hc (by omega) ((wf.incl z).push (k:=n) (v:=(nums e x-1:Nat))
          (show nums e x-1 ≤ Z.x by omega))
        ((hn.incl z).num s) (((t.incl z).push (k:=n) _).add (A:=predF x) (show nums e x-1 = nums e x-1 from rfl))
    · exact natLe (a:=nums e x) ((hn.incl z) x) (Nat.le_trans lx z.le) (Nat.sub_le _ _) s hc (by omega)
  | @induction g Γ d d' a x f i _ _ u v =>
    intro q c W e hk hc hh wf hn t
    have r := rank_rel a
    have f1 := f.1
    have f2 := f.2
    have hg : high g < c := by simp only [high] at f2; omega
    let A : Form (n::g) := .conj (isN .z) (rel a)
    have rA : rank A ≤ rank a + 3 := by simp only [A,rank,rank_isN]; omega
    have rA' : rank A + 5 < c := by omega
    -- split the failure of A
    have split : ∀ {Z : World q c} {i : Nat}, Incl W Z → i ≤ Z.x → 21 ≤ Z.h → Sat A.neg Z (en e i) →
        (∀ Y : World q c, Incl Z Y → M Y i → Y.h+1 = Z.h → False) →
        ∃ Y : World q c, Incl Z Y ∧ Y.h+2 = Z.h ∧ N Y i ∧ Sat (rel a).neg Y (en e i) := by
      intro Z i w ix hh no onM
      obtain ⟨Y,y,ly,s|s⟩ := Z.emN (a:=i) ix hc (by omega)
      · obtain ⟨X,x',lx,s'|s'⟩ := Y.em (rel a) (en e i) (by omega) (by omega) (by omega)
          (((wf.incl w).incl y).push (k:=n) (v:=(i:Nat)) (Nat.le_trans ix y.le))
        · exact (Sat.conflict (A:=A) ((no.incl y).incl x') ⟨(sat_isN (g:=n::g) (e:=en e i) .z).mpr (s.incl x'),s'⟩).elim
        · exact ⟨X,y.trans x',by omega,s.incl x',s'⟩
      · exact (onM Y y s ly).elim
    have na : Sat (rel a).neg W (en e (nums e x)) := by
      have h := t _ i
      rw [rel,Form.atV,rel_ren] at h
      exact (sat_atV_neg (rel a) x).mp h
    refine W.ind A e wf (a:=nums e x) (wf x) (hn x) (fun Z i => Sat A.neg Z (en e i))
      (fun s i => s.incl i) (fun _ _ s => s) ?_ ?_ (20+d) (20+d') ?_ ?_ hc rA' hg (by omega) (by omega) (by omega)
    · intro Z i w ix hh
      exact Z.em A (en e i) hh (by omega) (by omega) ((wf.incl w).push (k:=n) (v:=(i:Nat)) ix)
    · intro Z w Y f' m s
      exact na.incl w Y f' (m.weaken (by simp only [A,rank]; omega)) s.2
    · intro Z w hh s
      obtain ⟨Y,y,ly,nY,s'⟩ := split w (Nat.zero_le _) (by omega) s (fun Y y m l => natZero m hc (by omega))
      have j := w.trans y
      exact u Y (en e (0:Nat)) hk hc (by omega) ((wf.incl j).push (k:=n) (v:=(0:Nat)) (Nat.zero_le _))
        ((hn.incl j).num nY) ((((t.incl j).push (k:=n) _).add (A:=.neg a) s').add (A:=zeroF .z) (show (0:Nat) = 0 from rfl))
    · intro Z i w hh ix s no
      have ni : N Z i := (sat_isN (g:=n::g) (e:=en e i) .z).mp s.1
      obtain ⟨Y,y,ly,nY,s'⟩ := split w ix (by omega) no
        (fun Y y m l => natSucc (ni.incl y) m (Nat.le_trans ix y.le) hc (by omega))
      have j := w.trans y
      have ly' := y.le
      have ii : i ≤ Y.x := by omega
      have i1 : i+1 ≤ Y.x := by omega
      have wf1 : Wf Y (en e i) := (wf.incl j).push (k:=n) (v:=(i:Nat)) ii
      refine v Y (en (en e i) (i+1)) hk hc (by omega) (wf1.push (k:=n) (v:=(i+1:Nat)) i1)
        (((hn.incl j).num (ni.incl y)).num nY)
        (((((t.incl j).push (k:=n) (i:Nat)).push (k:=n) (i+1:Nat)).add (A:=.neg (a.ren (keepArg n n))) ?_).add
          (A:=a.up n) ?_ |>.add (A:=succF (.s .z) .z) (show i+1 = i+1 from rfl))
      · rw [rel,rel_ren]
        exact (sat_keep (k:=n) (t:=n) (rel a).neg (i+1:Nat) (i:Nat)).mpr s'
      · rw [Form.up,rel_ren]
        exact (sat_up (k:=n) (rel a) (i+1:Nat)).mpr (s.2.incl y)
  | @collect g k Γ d a f f' _ u =>
    intro q c W e hk hc hh wf hn t
    have r := rank_rel a
    have hw : high (k::pwr k::g) < c := by simp only [high,typeSlot] at f' ⊢; omega
    obtain ⟨Z,X,z,lz,gX,s⟩ := W.comp (rel a) e wf (by omega) hw (by simp only [typeSlot]; omega)
    refine u Z (push e X) hk hc (by omega) ((wf.incl z).push gX) ((hn.incl z).set X) (((t.incl z).push X).add ?_)
    cases k with
    | pwr k =>
      have eq : rel (setDef a) = setDef (rel a) := by
        change Form.neg (.ex (pwr k) (.neg (.iffF _ (rel (a.ren (keepArg (pwr k) (pwr (pwr k)))))))) = _
        rw [rel_ren]; rfl
      rw [eq]; exact s
    | n =>
      change Sat (.neg (.ex n (.conj (isN .z) (.neg (.iffF (.mem (.s .z) .z)
        (rel (a.ren (keepArg n (pwr n))))))))) Z (push e X)
      rw [rel_ren]
      intro Y f1 m ⟨y,gy,_,no⟩
      exact s Y f1 (m.weaken (by simp only [rank]; omega)) ⟨y,gy,no⟩

/-! ### The number i itself -/
theorem named' : ∀ (s i : Nat) {q c : Nat} (W : World q c), i ≤ tw s → i ≤ W.x → 10 < c → 18+s < W.h →
    M W i → False := by
  intro s
  induction s with
  | zero =>
    intro i q c W hi ix hc hh m
    obtain rfl := Nat.le_zero.mp hi
    exact natZero m hc (by omega)
  | succ s ih =>
    intro i q c W hi ix hc hh m
    by_cases l : i ≤ tw s
    · exact ih i W l ix hc (by omega) m
    obtain ⟨Z,z,lz,t|t⟩ := W.emN (a:=tw s) (by omega) hc (by omega)
    · have := z.le
      exact natExp t (by omega) (by omega) hi (m.incl z) hc (by omega)
    · have := z.le
      exact ih (tw s) Z (Nat.le_refl _) (by omega) hc (by omega) t

theorem chain_big (n : Nat) : ∀ j, j ≤ n → ∃ x, 2^(j+1) ≤ x ∧
    Legal (chain n j) ∧ Good ⟨n-j,chain n j⟩ ∧ F ⟨n-j,chain n j⟩ x ≤ B n := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨2,by decide,.empty,root_good n,Nat.le_refl _⟩
  | succ j ih =>
    intro h
    obtain ⟨x,a,b,g,v⟩ := ih (by omega)
    have e : n-j = (n-(j+1))+1 := by omega
    rw [e] at g v
    have : j+1 < 2^(j+1) := Nat.lt_two_pow_self
    exact ⟨2^x,Nat.pow_le_pow_right (by decide) (by omega),b.put _,g.inv (low_rel _ _),
      Nat.le_trans (F_low g (Nat.le_refl _)) v⟩

/-- A first world of height H and width c inside the call tree of B i. -/
theorem initial' (i H c : Nat) (pos : 1 ≤ c) (hc : c ≤ H) (hi : H+c ≤ i) (big : i ≤ 2^(i-H+1)) :
    ∃ W : World (B i + 1) c, W.h = H ∧ i ≤ W.x := by
  obtain ⟨x,a,b,g,v⟩ := chain_big i (i-H) (by omega)
  have e : i-(i-H) = H := by omega
  rw [e] at g v
  have two : 2^1 ≤ 2^(i-H+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨⟨H,chain i (i-H),x,b,g,Nat.lt_succ_of_le v,by omega,by change 1 ≤ H; omega,?_⟩,rfl,Nat.le_trans big a⟩
  intro p hp
  have t := chain_native i (i-H) p (by omega)
  rw [e] at t
  exact ⟨by rw [chain_length]; omega,t.1,Nat.le_trans hc t.2⟩

/-- Explicit form. H is the height of the first world, s bounds log* of i. -/
theorem Der.witness_at {R : Nat → Nat → Prop} (p : Der K d [(bound R).neg]) {i s H : Nat}
    (hs : i ≤ tw s) (h1 : 20+d ≤ H) (h2 : 20+s ≤ H) (h3 : K+8 ≤ H) (h4 : H+max (K+8) 11 ≤ i)
    (big : i ≤ 2^(i-H+1)) : ∃ w, w ≤ B i ∧ R i w := by
  obtain ⟨W,h,nx⟩ := initial' i H (max (K+8) 11) (by omega) (by omega) h4 big
  apply Classical.byContradiction
  intro no
  obtain ⟨Z,z,lz,t|t⟩ := W.emN (a:=i) nx (by omega) (by omega)
  · have ix : i ≤ Z.x := Nat.le_trans nx z.le
    refine Der.sound p Z (nilEnv _ _) (by omega) (by omega) (by omega) (nil_wf Z) (fun x => nomatch x) ?_
    intro a m
    obtain rfl := List.mem_singleton.mp m
    refine sat_nn (A:=.ex n (.conj (isN .z) (.neg (.ex n (.conj (isN .z) (.ar fun v => R (v (.s .z)) (v .z))))))) ?_
    refine ⟨(i:Nat),ix,t,?_⟩
    rintro Y f m ⟨w,bw,_,r⟩
    exact no ⟨w,Nat.le_of_lt_succ (Nat.lt_of_le_of_lt bw Y.less),r⟩
  · exact named' s i Z hs (Nat.le_trans nx z.le) (by omega) (by omega) t

theorem dbl_pow (m : Nat) (h : 3 ≤ m) : 2*m ≤ 2^m := by
  induction h with
  | refl => decide
  | @step m l ih => rw [Nat.pow_succ]; have : 3 ≤ m := l; omega
theorem tw_step (m t : Nat) (h : 3 ≤ m) (l : m ≤ t) : 2*m ≤ 2^t :=
  Nat.le_trans (dbl_pow m h) (Nat.pow_le_pow_right (by decide) l)
theorem tw_big (t : Nat) : 1000*(t+1) ≤ tw (5+t) := by
  induction t with
  | zero => exact Nat.le_of_ble_eq_true rfl
  | succ t ih =>
    have h := tw_step (1000*(t+1)) (tw (5+t)) (by omega) ih
    refine Nat.le_trans ?_ (show 2*(1000*(t+1)) ≤ tw (5+(t+1)) from h)
    clear h ih
    omega

/-- The threshold as a function of weight and width. -/
theorem Der.witness {R : Nat → Nat → Prop} (p : Der K d [(bound R).neg]) :
    ∀ i, 2*max d K+51 ≤ i → ∃ w, w ≤ B i ∧ R i w := by
  intro i hi
  have l := tw_big (i/1000)
  refine Der.witness_at p (s:=5+i/1000) (H:=max (20+max d (5+i/1000)) (K+8)) (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_
  have a : i/2 < 2^(i/2) := Nat.lt_two_pow_self
  have b : 2^(i/2+1) ≤ 2^(i-max (20+max d (5+i/1000)) (K+8)+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at b
  omega
end
end BBZ.Free
