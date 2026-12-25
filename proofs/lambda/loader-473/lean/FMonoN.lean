-- maxilism | CC BY 4.0
import FMono
import FRuleN

/-! The level of the 473-bit term is valN o h, the value of the rule `DoneN` at height h with counter o on the empty
    table. Main result: valN o h < valN o (h+1) for o ≥ 2. The proof is that of FMono. The entries and accumulators of
    the raised run stay at least those of the lower run: a rejection gives m^n ≤ m'^n', and the children of returns are
    entered with the accumulators. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Free
noncomputable section
variable {W V : JT} {r t : J} {i j k l m n x y h : Nat}

/-! ### Results never fall below the accumulator -/
def leastN : TaskN → Nat
  | .main _ m _ => m
  | .outer _ _ m _ => m
  | .inner _ _ m _ _ => m
/-- The counter of the call a task belongs to. -/
def entryN : TaskN → Nat
  | .main _ m _ => m
  | .outer _ n _ _ => n
  | .inner _ n _ _ _ => n

theorem DoneN.ge {T : TaskN} (d : DoneN T y) : 1 ≤ entryN T → leastN T ≤ y := by
  induction d with
  | stop => intro _; exact Nat.le_refl _
  | @main W n k q y _ _ a b =>
    intro e
    have h1 : n^n ≤ q := a e
    have h2 : q ≤ y := b (Nat.le_trans (Nat.one_le_pow _ _ (by change 1 ≤ n at e; omega)) h1)
    exact Nat.le_trans (self_ge n) (Nat.le_trans h1 h2)
  | outerNil => intro _; exact Nat.le_refl _
  | outerCons _ _ a b => intro e; exact Nat.le_trans (a e) (b e)
  | innerNil => intro _; exact Nat.le_refl _
  | skip _ _ a => intro e; exact Nat.le_trans (le_pow_self e) (a e)
  | @call W n m r t ts x y _ _ _ _ a b =>
    intro e
    have hx : m ≤ x := by
      rcases Nat.eq_zero_or_pos m with z|p
      · rw [z]; exact Nat.zero_le _
      · exact a p
    exact Nat.le_trans hx (b e)

theorem DoneN.main_ge {W : JT} {h : Nat} (d : DoneN (.main W m h) y) : m ≤ y := by
  rcases Nat.eq_zero_or_pos m with z|p
  · rw [z]; exact Nat.zero_le _
  · exact d.ge p

/-! ### The raised run -/
structure UpsN (W W' : JT) (m m' : Nat) : Prop where
  tab : flat W' = raise (flat W)
  al : Aligned m W
  gp : Gapped3 W
  al' : Aligned m' W'
  gp' : Gapped3 W'
  lo : 2 ≤ m
  le : m ≤ m'

/-- The accumulators of two matched return loops with entries n ≤ n'. -/
structure Accs (n n' m m' : Nat) : Prop where
  low : n^n ≤ m
  low' : n'^n' ≤ m'
  le : m ≤ m'

/-- The task S on the raised side that belongs to T. -/
def MatchN : TaskN → TaskN → Prop
  | .main W m h, S => ∃ W' m', S = .main W' m' (h+1) ∧ UpsN W W' m m'
  | .outer W n m V, S => ∃ W' n' m' V', S = .outer W' n' m' V' ∧ UpsN W W' n n' ∧ Accs n n' m m' ∧
      flat V' = raise (flat V) ∧ (∀ r ∈ V, r ∈ W) ∧ ∀ r ∈ V', r ∈ W'
  | .inner W n m r ts, S => ∃ W' n' m' r' ts', S = .inner W' n' m' r' ts' ∧ UpsN W W' n n' ∧
      Accs n n' m m' ∧ r ∈ W ∧ r' ∈ W' ∧ r'.proj = up1 r.proj ∧ flat ts' = raise (flat ts) ∧
      (∀ t ∈ ts, t ∈ r.src) ∧ ∀ t ∈ ts', t ∈ r'.src
def LessN : TaskN → Nat → Nat → Prop
  | .main _ _ _, y, z => y < z
  | _, y, z => y ≤ z

theorem fires_up {W' : JT} {n' : Nat} {r' t' : J} (u : UpsN W W' n n') (hr : r ∈ W) (hr' : r' ∈ W')
    (ht : t ∈ r.src) (ht' : t' ∈ r'.src) (er : r'.proj = up1 r.proj) (et : t'.proj = up1 t.proj) :
    Fires2 r' t' ↔ Fires2 r t := by
  rw [fires_flat u.al' u.gp'.gapped hr' ht',fires_flat u.al u.gp.gapped hr ht,er,et,passes_raise]
  simp

theorem raisedN {T : TaskN} (d : DoneN T y) :
    ∀ {S : TaskN} {z : Nat}, MatchN T S → DoneN S z → LessN T y z := by
  induction d with
  | @stop W m =>
    rintro S z ⟨W',m',rfl,u⟩ d
    change m < z
    cases d with
    | main a b =>
      cases b
      have lo' := Nat.le_trans u.lo u.le
      have g : m'^m' ≤ z := a.ge (by change 1 ≤ m'; omega)
      exact Nat.lt_of_le_of_lt u.le (Nat.lt_of_lt_of_le (self_gt lo') g)
  | @main W m k q y a _ ia ib =>
    rintro S z ⟨W',m',rfl,u⟩ d
    change y < z
    cases d with
    | @main _ _ _ q' _ a' b' =>
      have lo' := Nat.le_trans u.lo u.le
      have g1 : m < q := Nat.lt_of_lt_of_le (self_gt u.lo) (a.ge (by have := u.lo; change 1 ≤ m; omega))
      have g2 : m' < q' := Nat.lt_of_lt_of_le (self_gt lo') (a'.ge (by change 1 ≤ m'; omega))
      have le : q ≤ q' := ia ⟨W',m',_,W',rfl,u,⟨Nat.le_refl _,Nat.le_refl _,self_mono u.lo u.le⟩,
        u.tab,fun _ p => p,fun _ p => p⟩ a'
      refine ib ⟨_,_,rfl,?_⟩ b'
      refine ⟨?_,u.al.add u.lo g1 k,u.gp.add _ _,u.al'.add lo' g2 _,u.gp'.add _ _,
        Nat.le_trans u.lo (Nat.le_of_lt g1),le⟩
      rw [flat_addJ,flat_addJ,u.tab,raise_put]
  | outerNil =>
    rintro S z ⟨W',n',m',V',rfl,u,s,e,_,_⟩ d
    cases flat_nil_raise e
    cases d; exact s.le
  | @outerCons W n m r rs x y a _ ia ib =>
    rintro S z ⟨W',n',m',V',rfl,u,s,e,hs,hs'⟩ d
    obtain ⟨r',U,rfl,er,eU⟩ := flat_cons_raise e
    cases d with
    | @outerCons _ _ _ _ _ x' _ a' b' =>
      have hr := hs r (.head _)
      have hr' := hs' r' (.head _)
      have es : flat r'.src = raise (flat r.src) := by
        have := congrArg Row.src er
        simpa using this
      have le : x ≤ x' := ia ⟨W',n',m',r',_,rfl,u,s,hr,hr',er,es,fun _ p => p,fun _ p => p⟩ a'
      have lo' := Nat.le_trans u.lo u.le
      have gx : m ≤ x := a.ge (by have := u.lo; change 1 ≤ n; omega)
      have gx' : m' ≤ x' := a'.ge (by change 1 ≤ n'; omega)
      exact ib ⟨W',n',x',U,rfl,u,⟨Nat.le_trans s.low gx,Nat.le_trans s.low' gx',le⟩,eU,
        fun q p => hs q (.tail _ p),fun q p => hs' q (.tail _ p)⟩ b'
  | innerNil =>
    rintro S z ⟨W',n',m',r',V',rfl,u,s,_,_,_,e,_,_⟩ d
    cases flat_nil_raise e
    cases d; exact s.le
  | @skip W n m r t ts y no _ ih =>
    rintro S z ⟨W',n',m',r',V',rfl,u,s,hr,hr',er,e,hs,hs'⟩ d
    obtain ⟨t',U,rfl,et,eU⟩ := flat_cons_raise e
    have ht := hs t (.head _)
    have ht' := hs' t' (.head _)
    have guard := fires_up u hr hr' ht ht' er et
    have no2 : ¬Fires2 r t := (rejects_iff u.al u.gp hr ht).mp no
    cases d with
    | skip _ b' =>
      have lo' := Nat.le_trans u.lo u.le
      have p1 : 1 ≤ n := by have := u.lo; omega
      have p1' : 1 ≤ n' := by omega
      have pm' : 1 ≤ m' := Nat.le_trans (Nat.one_le_pow _ _ (by omega)) s.low'
      have a1 : n^n ≤ m^n := Nat.le_trans s.low (le_pow_self p1)
      have a2 : n'^n' ≤ m'^n' := Nat.le_trans s.low' (le_pow_self p1')
      have a3 : m^n ≤ m'^n' :=
        Nat.le_trans (Nat.pow_le_pow_left s.le n) (Nat.pow_le_pow_right pm' u.le)
      exact ih ⟨W',n',m'^n',r',U,rfl,u,⟨a1,a2,a3⟩,hr,hr',er,eU,fun q p => hs q (.tail _ p),
        fun q p => hs' q (.tail _ p)⟩ b'
    | call yes _ _ _ => exact (no2 (guard.mp yes)).elim
  | @call W n m r t ts x y yes _ a _ ia ib =>
    rintro S z ⟨W',n',m',r',V',rfl,u,s,hr,hr',er,e,hs,hs'⟩ d
    obtain ⟨t',U,rfl,et,eU⟩ := flat_cons_raise e
    have ht := hs t (.head _)
    have ht' := hs' t' (.head _)
    have guard := fires_up u hr hr' ht ht' er et
    cases d with
    | skip no' _ =>
      exact ((rejects_iff u.al' u.gp' hr' ht').mp no' (guard.mpr yes)).elim
    | @call _ _ _ _ _ _ x' _ yes' _ a' b' =>
      have lo' := Nat.le_trans u.lo u.le
      have ab : Pairing n W r t := ⟨u.al,hr,ht,(guard_eq u.al u.gp.gapped hr ht).mp yes⟩
      have ab' : Pairing n' W' r' t' := ⟨u.al',hr',ht',(guard_eq u.al' u.gp'.gapped hr' ht').mp yes'⟩
      have ek : r'.k = r.k+1 := by have := congrArg Row.k er; simpa using this
      have el : t'.src.length = t.src.length := by
        have := congrArg (fun a => a.src.length) et; simpa using this
      have tab : flat (copyJ lean3 W' r' t' n') = raise (flat (copyJ lean3 W r t n)) := by
        rw [position,position,u.tab,er,el,ret_raise (by simpa using ab.small)]
      have lom : 2 ≤ m := Nat.le_trans u.lo (Nat.le_trans (self_ge n) s.low)
      have lt : x < x' := by
        rw [ek] at a'
        exact ia ⟨_,_,rfl,tab,copy' ab u.lo s.low,u.gp.copy ab u.lo,copy' ab' lo' s.low',
          u.gp'.copy ab' lo',lom,s.le⟩ a'
      have gx : m ≤ x := a.main_ge
      have gx' : m' ≤ x' := a'.main_ge
      exact ib ⟨W',n',x',r',U,rfl,u,⟨Nat.le_trans s.low gx,Nat.le_trans s.low' gx',
        Nat.le_of_lt lt⟩,hr,hr',er,eU,fun q p => hs q (.tail _ p),fun q p => hs' q (.tail _ p)⟩ b'

/-! ### The label -/
/-- The value of the 473-bit program at height h with counter o and the empty table. -/
def valN (o h : Nat) : Nat := if lo : 2 ≤ o then (startsN lo h).choose else 0
theorem valN_runs {o : Nat} (lo : 2 ≤ o) (h : Nat) : DoneN (.main [] o h) (valN o h) := by
  rw [valN,dite_eq_left lo]; exact (startsN lo h).choose_spec.1
theorem valN_ge {o : Nat} (lo : 2 ≤ o) (h : Nat) : o ≤ valN o h := (valN_runs lo h).main_ge
theorem valN_step {o : Nat} (lo : 2 ≤ o) (h : Nat) : valN o h < valN o (h+1) :=
  raisedN (valN_runs lo h) ⟨[],o,rfl,rfl,.nil o,.nil,.nil o,.nil,lo,Nat.le_refl _⟩ (valN_runs lo (h+1))
theorem valN_lt {o : Nat} (lo : 2 ≤ o) {h k : Nat} (l : h < k) : valN o h < valN o k := by
  induction l with
  | refl => exact valN_step lo h
  | step _ ih => exact Nat.lt_trans ih (valN_step lo _)
theorem valN_le {o : Nat} (lo : 2 ≤ o) {h k : Nat} (l : h ≤ k) : valN o h ≤ valN o k := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (valN_lt lo l)
end
end BBZ.Free
