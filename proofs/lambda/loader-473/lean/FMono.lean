-- maxilism | CC BY 4.0
import FValue

/-! The level values of the 511-bit rule: val o h, the value of FRule's rule `Done` at height h with counter o on the
    empty table. Main result: val o h < val o (h+1) for o ≥ 2. The proof raises every level of the table and the height by
    one. The guard and the cut depend only on positions, and matching only on the order of two levels, so the two runs
    make the same calls in the same order until the lower run stops at height 0. There the raised run is at height 1.
    With its counter m' ≥ m ≥ 2 it starts its returns at m'^m', which is above m, and no later call lowers the counter.
    FMonoN repeats the proof for the rule of the 473-bit term and uses the lemmas on raised tables of this file. -/
set_option autoImplicit false
namespace BBZ.Free
noncomputable section
variable {W V : JT} {r t : J} {i j k l m n x y h : Nat} {A B : Tab}

/-! ### Raising all levels -/
def up1 : Row → Row
  | .mk k B f => .mk (k+1) (B.map up1) f
def raise (A : Tab) : Tab := A.map up1

@[simp] theorem up1_k (a : Row) : (up1 a).k = a.k+1 := by cases a; rw [up1]; rfl
@[simp] theorem up1_src (a : Row) : (up1 a).src = raise a.src := by cases a; rw [up1]; rfl
@[simp] theorem up1_f (a : Row) : (up1 a).f = a.f := by cases a; rw [up1]; rfl
@[simp] theorem raise_length (A : Tab) : (raise A).length = A.length := List.length_map _
@[simp] theorem raise_nil : raise [] = [] := rfl
theorem up1_shift (g : Nat → Nat) (a : Row) : up1 (a.shift g) = (up1 a).shift g := by
  cases a; simp only [Row.shift,up1,Row.mk_k,Row.mk_src,Row.mk_f]
theorem raise_put (k : Nat) (A : Tab) : raise (put k A) = put (k+1) (raise A) := by
  simp only [raise,put,List.map_append,List.map_cons,List.map_nil,up1]
theorem cell_raise (hi : i < A.length) : cell (raise A) i = up1 (cell A i) := by
  rw [cell_val (by simpa using hi),cell_val hi]; simp [raise]
theorem level_raise (hi : i < A.length) : level (raise A) i = level A i + 1 := by
  rw [level,cell_raise hi,up1_k]; rfl
theorem home_raise (hi : i < A.length) : Home (raise A) i ↔ Home A i := by
  rw [Home,Home,cell_raise hi,up1_src,raise_length]
theorem low_raise (hi : i < A.length) : Low (raise A) i j ↔ Low A i j := by
  unfold Low
  rw [raise_length]
  constructor
  · rintro ⟨a,b⟩; rw [level_raise a,level_raise hi] at b; exact ⟨a,by omega⟩
  · rintro ⟨a,b⟩; rw [level_raise a,level_raise hi]; exact ⟨a,by omega⟩
open Classical in
theorem move_raise (hi : i < A.length) (f : Nat → Nat) : move (raise A) f i = move A f i := by
  funext x
  have e : (fun j => Low (raise A) i j ∧ f j = x) = fun j => Low A i j ∧ f j = x := by
    funext j; rw [low_raise hi]
  have key : ∀ P Q : Nat → Prop, P = Q → ∀ n : Nat,
      (if x < i then x else if h : ∃ j, P j then h.choose else n) =
      (if x < i then x else if h : ∃ j, Q j then h.choose else n) := by
    intro P Q h n; subst h; rfl
  have h := key _ _ e (A.length+x)
  unfold move
  rw [raise_length]
  exact h
theorem glue_raise (B A : Tab) (g : Nat → Nat) : raise (glue B A g) = glue (raise B) (raise A) g := by
  simp only [raise,glue,List.map_append,List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => up1_shift g a
theorem ret_raise {a : Row} (hi : i < a.src.length) :
    retTab (raise A) (up1 a) i = raise (retTab A a i) := by
  unfold retTab
  rw [up1_src,up1_f,move_raise hi,glue_raise]
theorem passes_raise (a : Row) (i : Nat) : Passes (up1 a) i ↔ Passes a i := by
  unfold Passes
  rw [up1_src,up1_f,raise_length]
  constructor
  · rintro ⟨x,y,z⟩; exact ⟨x,(home_raise x).mp y,z⟩
  · rintro ⟨x,y,z⟩; exact ⟨x,(home_raise x).mpr y,z⟩

/-! ### The guard only depends on the positions -/
theorem fires_flat (a : Aligned m W) (z : Gapped W) (hr : r ∈ W) (ht : t ∈ r.src) :
    Fires2 r t ↔ Passes r.proj t.proj.src.length ∧ t.proj.f t.proj.src.length = t.proj.src.length := by
  rw [guard_eq a z hr ht,J.proj_src,J.proj_f,flat_length]
  obtain ⟨_,b⟩ := a.from_row hr
  constructor
  · intro f
    have ab : Pairing m W r t := ⟨a,hr,ht,f⟩
    refine ⟨ab.passes,?_⟩
    obtain ⟨l,e,g,c⟩ := b.rep ht
    obtain ⟨_,hb,hs⟩ := of_key g
    have z := b.mark l
    have eq := Nat.le_antisymm (by rw [c,hb]; exact f.2) (z.low e)
    exact ((congrArg List.length hs.symm).trans (z.home e eq)).symm
  · rintro ⟨p,e⟩
    obtain ⟨f,_⟩ := eligible_fires a hr p
    obtain ⟨_,_,g,c⟩ := b.rep ht
    have e' : t.anchor = t.src.length := e
    rw [e'] at g c
    obtain ⟨_,hb,_⟩ := of_key g
    unfold Fires at f ⊢
    rw [hb,c] at f
    exact f

/-! ### Results never fall below the counter -/
theorem self_ge (m : Nat) : m ≤ m^m := by
  rcases Nat.lt_or_ge m 2 with l|l
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl <;> decide
  · exact Nat.le_of_lt (self_gt l)
def least : Task → Nat
  | .main _ m _ => m
  | .outer _ m _ => m
  | .inner _ m _ _ => m
  | .grow _ m _ _ => m
theorem Done.ge {T : Task} (d : Done lean3 T y) : least T ≤ y := by
  induction d with
  | stop => exact Nat.le_refl _
  | @main W m k r y _ _ a b => exact Nat.le_trans (self_ge m) (Nat.le_trans a b)
  | outerNil => exact Nat.le_refl _
  | outerCons _ _ a b => exact Nat.le_trans a b
  | innerNil => exact Nat.le_refl _
  | skip _ _ a => exact a
  | @call W m r t ts x y _ _ _ _ a b => exact Nat.le_trans (self_ge m) (Nat.le_trans a b)

/-! ### The raised run -/
structure Ups (W W' : JT) (m m' : Nat) : Prop where
  tab : flat W' = raise (flat W)
  al : Aligned m W
  gp : Gapped W
  al' : Aligned m' W'
  gp' : Gapped W'
  lo : 2 ≤ m
  le : m ≤ m'

theorem Ups.more {W W' : JT} {m m' n n' : Nat} (u : Ups W W' m m') (a : m ≤ n) (b : m' ≤ n')
    (c : n ≤ n') : Ups W W' n n' :=
  ⟨u.tab,u.al.weaken a,u.gp,u.al'.weaken b,u.gp',Nat.le_trans u.lo a,c⟩

/-- The task S on the raised side that belongs to T. -/
def Match : Task → Task → Prop
  | .main W m h, S => ∃ W' m', S = .main W' m' (h+1) ∧ Ups W W' m m'
  | .outer W m V, S => ∃ W' m' V', S = .outer W' m' V' ∧ Ups W W' m m' ∧ flat V' = raise (flat V) ∧
      (∀ r ∈ V, r ∈ W) ∧ ∀ r ∈ V', r ∈ W'
  | .inner W m r ts, S => ∃ W' m' r' ts', S = .inner W' m' r' ts' ∧ Ups W W' m m' ∧ r ∈ W ∧ r' ∈ W' ∧
      r'.proj = up1 r.proj ∧ flat ts' = raise (flat ts) ∧ (∀ t ∈ ts, t ∈ r.src) ∧ ∀ t ∈ ts', t ∈ r'.src
  | .grow _ _ _ _, _ => False
def Less : Task → Nat → Nat → Prop
  | .main _ _ _, y, z => y < z
  | _, y, z => y ≤ z

theorem flat_cons_raise {V' : JT} (e : flat V' = raise (flat (r::V))) :
    ∃ r' U, V' = r'::U ∧ r'.proj = up1 r.proj ∧ flat U = raise (flat V) := by
  cases V' with
  | nil => simp [flat,raise] at e
  | cons r' U =>
    simp only [flat,raise,List.map_cons,List.cons.injEq] at e
    exact ⟨r',U,rfl,e.1,e.2⟩
theorem flat_nil_raise {V' : JT} (e : flat V' = raise (flat [])) : V' = [] := by
  cases V' with
  | nil => rfl
  | cons _ _ => simp [flat,raise] at e

theorem raised {T : Task} (d : Done lean3 T y) : ∀ {S : Task} {z : Nat}, Match T S → Done lean3 S z → Less T y z := by
  induction d with
  | @stop W m =>
    rintro S z ⟨W',m',rfl,u⟩ d
    change m < z
    cases d with
    | main a b =>
      cases b
      have g : m'^m' ≤ z := a.ge
      exact Nat.lt_of_le_of_lt u.le (Nat.lt_of_lt_of_le (self_gt (Nat.le_trans u.lo u.le)) g)
  | @main W m k q y a _ ia ib =>
    rintro S z ⟨W',m',rfl,u⟩ d
    change y < z
    cases d with
    | @main _ _ _ q' _ a' b' =>
      have lo' := Nat.le_trans u.lo u.le
      have g1 : m < q := Nat.lt_of_lt_of_le (self_gt u.lo) a.ge
      have g2 : m' < q' := Nat.lt_of_lt_of_le (self_gt lo') a'.ge
      have le : q ≤ q' := ia ⟨W',_,W',rfl,u.more (self_ge m) (self_ge m') (self_mono u.lo u.le),u.tab,
        fun _ p => p,fun _ p => p⟩ a'
      refine ib ⟨_,_,rfl,?_⟩ b'
      refine ⟨?_,u.al.add u.lo g1 k,u.gp.add _ _,u.al'.add lo' g2 _,u.gp'.add _ _,
        Nat.le_trans u.lo (Nat.le_of_lt g1),le⟩
      rw [flat_addJ,flat_addJ,u.tab,raise_put]
  | outerNil =>
    rintro S z ⟨W',m',V',rfl,u,e,_,_⟩ d
    cases flat_nil_raise e
    cases d; exact u.le
  | @outerCons W m r rs x y a _ ia ib =>
    rintro S z ⟨W',m',V',rfl,u,e,s,s'⟩ d
    obtain ⟨r',U,rfl,er,eU⟩ := flat_cons_raise e
    cases d with
    | @outerCons _ _ _ _ x' _ a' b' =>
      have hr := s r (.head _)
      have hr' := s' r' (.head _)
      have es : flat r'.src = raise (flat r.src) := by
        have := congrArg Row.src er
        simpa using this
      have le : x ≤ x' := ia ⟨W',m',r',_,rfl,u,hr,hr',er,es,fun _ p => p,fun _ p => p⟩ a'
      exact ib ⟨W',x',U,rfl,u.more a.ge a'.ge le,eU,fun q p => s q (.tail _ p),
        fun q p => s' q (.tail _ p)⟩ b'
  | innerNil =>
    rintro S z ⟨W',m',r',V',rfl,u,_,_,_,e,_,_⟩ d
    cases flat_nil_raise e
    cases d; exact u.le
  | @skip W m r t ts y no _ ih =>
    rintro S z ⟨W',m',r',V',rfl,u,hr,hr',er,e,s,s'⟩ d
    obtain ⟨t',U,rfl,et,eU⟩ := flat_cons_raise e
    have ht := s t (.head _)
    have ht' := s' t' (.head _)
    have guard : Fires2 r' t' ↔ Fires2 r t := by
      rw [fires_flat u.al' u.gp' hr' ht',fires_flat u.al u.gp hr ht,er,et,passes_raise]; simp
    cases d with
    | skip _ b' =>
      exact ih ⟨W',m',r',U,rfl,u,hr,hr',er,eU,fun q p => s q (.tail _ p),fun q p => s' q (.tail _ p)⟩ b'
    | call yes _ _ _ => exact (no (guard.mp yes)).elim
  | @call W m r t ts x y yes _ a _ ia ib =>
    rintro S z ⟨W',m',r',V',rfl,u,hr,hr',er,e,s,s'⟩ d
    obtain ⟨t',U,rfl,et,eU⟩ := flat_cons_raise e
    have ht := s t (.head _)
    have ht' := s' t' (.head _)
    have guard : Fires2 r' t' ↔ Fires2 r t := by
      rw [fires_flat u.al' u.gp' hr' ht',fires_flat u.al u.gp hr ht,er,et,passes_raise]; simp
    cases d with
    | skip no' _ => exact (no' (guard.mpr yes)).elim
    | @call _ _ _ _ _ x' _ yes' _ a' b' =>
      have lo' := Nat.le_trans u.lo u.le
      have ab : Pairing m W r t := ⟨u.al,hr,ht,(guard_eq u.al u.gp hr ht).mp yes⟩
      have ab' : Pairing m' W' r' t' := ⟨u.al',hr',ht',(guard_eq u.al' u.gp' hr' ht').mp yes'⟩
      have ek : r'.k = r.k+1 := by have := congrArg Row.k er; simpa using this
      have el : t'.src.length = t.src.length := by
        have := congrArg (fun a => a.src.length) et; simpa using this
      have tab : flat (copyJ lean3 W' r' t' m') = raise (flat (copyJ lean3 W r t m)) := by
        rw [position,position,u.tab,er,el,ret_raise (by simpa using ab.small)]
      have lt : x < x' := by
        rw [ek] at a'
        exact ia ⟨_,_,rfl,tab,copy ab lean3_ok u.lo,u.gp.copy lean3_ok ab u.lo,copy ab' lean3_ok lo',
          u.gp'.copy lean3_ok ab' lo',Nat.le_trans u.lo (self_ge m),self_mono u.lo u.le⟩ a'
      exact ib ⟨W',x',r',U,rfl,u.more (Nat.le_trans (self_ge m) a.ge) (Nat.le_trans (self_ge m') a'.ge)
        (Nat.le_of_lt lt),hr,hr',er,eU,fun q p => s q (.tail _ p),fun q p => s' q (.tail _ p)⟩ b'

/-! ### The label -/
/-- The value of the program at height h with counter o and the empty table. -/
def val (o h : Nat) : Nat := if lo : 2 ≤ o then (starts lean3_ok lo h).choose else 0
theorem val_runs {o : Nat} (lo : 2 ≤ o) (h : Nat) : Done lean3 (.main [] o h) (val o h) := by
  rw [val,dite_eq_left lo]; exact (starts lean3_ok lo h).choose_spec.1
theorem val_step {o : Nat} (lo : 2 ≤ o) (h : Nat) : val o h < val o (h+1) :=
  raised (val_runs lo h) ⟨[],o,rfl,rfl,.nil o,.nil,.nil o,.nil,lo,Nat.le_refl _⟩ (val_runs lo (h+1))
theorem val_lt {o : Nat} (lo : 2 ≤ o) {h k : Nat} (l : h < k) : val o h < val o k := by
  induction l with
  | refl => exact val_step lo h
  | step _ ih => exact Nat.lt_trans ih (val_step lo _)
theorem val_le {o : Nat} (lo : 2 ≤ o) {h k : Nat} (l : h ≤ k) : val o h ≤ val o k := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (val_lt lo l)
end
end BBZ.Free
