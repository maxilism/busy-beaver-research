import Eight

/-! Extremes of the M8 blank run, in the package's absolute-coordinate tape semantics. -/
namespace M8Span
open Eight
open Eight.Q

def m8 : Table
  | A,false => some ⟨true,true,B⟩   | A,true => some ⟨false,true,A⟩
  | B,false => some ⟨true,false,C⟩  | B,true => some ⟨true,false,F⟩
  | C,false => some ⟨true,true,D⟩   | C,true => some ⟨false,false,B⟩
  | D,false => some ⟨true,true,A⟩   | D,true => some ⟨true,false,E⟩
  | E,false => some ⟨true,false,H⟩  | E,true => some ⟨false,false,C⟩
  | F,false => some ⟨true,true,G⟩   | F,true => some ⟨true,false,D⟩
  | G,false => some ⟨false,true,G⟩  | G,true => some ⟨false,true,F⟩
  | H,false => some ⟨true,true,G⟩   | _,_ => none

theorem table_string : code m8 [A,B,C,D,E,F,G,H] =
    "1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LH0LC_1RG1LD_0RG0RF_1RG---" := by decide

abbrev cfg (t : Table) (i : Nat) := run t i blank

theorem cfg_succ (t : Table) (i : Nat) : cfg t (i+1) = step t (cfg t i) :=
  run_add t i 1 blank

/-- Any two consecutive instructions in opposite directions write one on the second. -/
def MarksTurns (t : Table) := ∀ q s a b v, t q s = some a →
  t a.dest v = some b → a.right ≠ b.right → b.bit = true

def MarksFirst (t : Table) := ∀ a, t A false = some a → a.bit = true

theorem m8_marksTurns : MarksTurns m8 := by
  intro q s a b v ha hb
  cases q <;> cases s <;> simp [m8] at ha <;> subst a <;>
    cases v <;> simp [m8] at hb <;> subst b <;> decide

theorem m8_marksFirst : MarksFirst m8 := by
  intro a ha
  simp [m8] at ha
  subst a
  rfl

private def behind (right : Bool) (c : Cfg) := if right then c.left else c.right

/-- A blank can only be pushed onto a stack that is already nonempty. -/
private def CanPush (t : Table) (c : Cfg) := ∀ a, t c.q c.read = some a →
  a.bit = true ∨ behind a.right c ≠ []

private theorem full_push {b : Bool} {xs : List Bool} (h : b = true ∨ xs ≠ []) :
    pushCell b xs = b :: xs := by
  cases b <;> cases xs <;> simp_all [pushCell]

private theorem canPush_step {t : Table} (turns : MarksTurns t) {c : Cfg}
    (ok : CanPush t c) : CanPush t (step t c) := by
  cases ha : t c.q c.read with
  | none => simpa only [step, ha] using ok
  | some a =>
    intro b hb
    simp only [step, ha] at hb ⊢
    have dest : (exec a c).q = a.dest := by cases h : a.right <;> simp [exec,h]
    have push := full_push (ok a ha)
    by_cases same : a.right = b.right
    · right
      rw [← same]
      cases hd : a.right <;> simp_all [behind, exec]
    · exact Or.inl (turns _ _ _ _ _ ha (dest ▸ hb) same)

private theorem canPush_cfg {t : Table} (first : MarksFirst t) (turns : MarksTurns t)
    (i : Nat) : CanPush t (cfg t i) := by
  induction i with
  | zero => exact fun a ha => Or.inl (first a ha)
  | succ i ih => rw [cfg_succ]; exact canPush_step turns ih

def leftEnd (c : Cfg) : Int := c.pos - c.left.length
def rightEnd (c : Cfg) : Int := c.pos + c.right.length

private theorem edges_step {t : Table} {c : Cfg} (ok : CanPush t c) :
    let d := step t c
    leftEnd d = min (leftEnd c) d.pos ∧ rightEnd d = max (rightEnd c) d.pos := by
  cases ha : t c.q c.read with
  | none => simp [step, ha, leftEnd, rightEnd]; omega
  | some a =>
    have push := full_push (ok a ha)
    cases hd : a.right
    · simp [behind, hd] at push
      cases hl : c.left <;> simp [step, ha, leftEnd, rightEnd, exec, hd, hl, push] <;> omega
    · simp [behind, hd] at push
      cases hr : c.right <;> simp [step, ha, leftEnd, rightEnd, exec, hd, hr, push] <;> omega

structure History (t : Table) (n : Nat) : Prop where
  covers : ∀ i, i ≤ n → leftEnd (cfg t n) ≤ (cfg t i).pos ∧ (cfg t i).pos ≤ rightEnd (cfg t n)
  leftVisited : ∃ i, i ≤ n ∧ (cfg t i).pos = leftEnd (cfg t n)
  rightVisited : ∃ i, i ≤ n ∧ (cfg t i).pos = rightEnd (cfg t n)

/-- At every time the stacks plus the scanned cell represent exactly the historical span. -/
theorem history {t : Table} (first : MarksFirst t) (turns : MarksTurns t) (n : Nat) :
    History t n := by
  induction n with
  | zero =>
    refine ⟨?_, ⟨0, Nat.le_refl _, rfl⟩, ⟨0, Nat.le_refl _, rfl⟩⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    change (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0
    decide
  | succ n ih =>
    have edges := edges_step (canPush_cfg first turns n)
    rw [← cfg_succ] at edges
    obtain ⟨hl, hr⟩ := edges
    constructor
    · intro i hi
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · obtain ⟨l, r⟩ := ih.covers i (by omega)
        omega
      · omega
    · obtain ⟨i, hi, eq⟩ := ih.leftVisited
      by_cases h : leftEnd (cfg t n) ≤ (cfg t (n+1)).pos
      · exact ⟨i, by omega, by omega⟩
      · exact ⟨n+1, by omega, by omega⟩
    · obtain ⟨i, hi, eq⟩ := ih.rightVisited
      by_cases h : (cfg t (n+1)).pos ≤ rightEnd (cfg t n)
      · exact ⟨i, by omega, by omega⟩
      · exact ⟨n+1, by omega, by omega⟩

/-- Both stacks use head-outward order with implicit blanks beyond the final entry. -/
def CanonicalStack (xs : List Bool) := xs = [] ∨ ∃ p, xs = p ++ [true]

private theorem canonical_push {xs : List Bool} (h : CanonicalStack xs) (b : Bool) :
    CanonicalStack (pushCell b xs) := by
  rcases h with rfl | ⟨p, rfl⟩
  · cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨[], rfl⟩
  · right
    refine ⟨b :: p, ?_⟩
    cases b <;> cases p <;> rfl

private theorem canonical_drop {xs : List Bool} (h : CanonicalStack xs) :
    CanonicalStack (xs.drop 1) := by
  rcases h with rfl | ⟨p, rfl⟩
  · exact Or.inl rfl
  · cases p with
    | nil => exact Or.inl rfl
    | cons b p => exact Or.inr ⟨p, rfl⟩

theorem canonical (t : Table) (n : Nat) :
    CanonicalStack (cfg t n).left ∧ CanonicalStack (cfg t n).right := by
  induction n with
  | zero => exact ⟨Or.inl rfl, Or.inl rfl⟩
  | succ n ih =>
    rw [cfg_succ]
    cases ha : t (cfg t n).q (cfg t n).read with
    | none => simpa [step, ha] using ih
    | some a =>
      cases hd : a.right <;> simp only [step, ha, exec, hd, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨canonical_drop ih.1, canonical_push ih.2 _⟩
      · exact ⟨canonical_push ih.1 _, canonical_drop ih.2⟩

/-- Absolute positions bearing one in the represented tape, including the scanned bit. -/
def Marked (c : Cfg) (x : Int) : Prop :=
  (x = c.pos ∧ c.read = true) ∨
  (∃ i : Nat, c.left[i]? = some true ∧ x = c.pos - (i+1 : Nat)) ∨
  (∃ i : Nat, c.right[i]? = some true ∧ x = c.pos + (i+1 : Nat))

theorem marked_bounds {c : Cfg} {x : Int} (hx : Marked c x) :
    leftEnd c ≤ x ∧ x ≤ rightEnd c := by
  unfold leftEnd rightEnd
  rcases hx with ⟨rfl,_⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · omega
  · obtain ⟨le,_⟩ := List.getElem?_eq_some_iff.mp hi
    omega
  · obtain ⟨le,_⟩ := List.getElem?_eq_some_iff.mp hi
    omega

theorem endpoints_marked {t : Table} {n : Nat} (scan : (cfg t n).read = true) :
    Marked (cfg t n) (leftEnd (cfg t n)) ∧ Marked (cfg t n) (rightEnd (cfg t n)) := by
  obtain ⟨l,r⟩ := canonical t n
  constructor
  · rcases l with h | ⟨p,h⟩
    · exact Or.inl ⟨by simp [leftEnd,h], scan⟩
    · exact Or.inr (Or.inl ⟨p.length, by simp [h], by simp [leftEnd,h]⟩)
  · rcases r with h | ⟨p,h⟩
    · exact Or.inl ⟨by simp [rightEnd,h], scan⟩
    · exact Or.inr (Or.inr ⟨p.length, by simp [h], by simp [rightEnd,h]⟩)

theorem m8_live_state (n : Nat) : (cfg m8 n).q ≠ Z := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [cfg_succ]
    generalize hc : cfg m8 n = c at *
    cases c with
    | mk q pos left read right =>
      cases q <;> cases read <;> simp_all [step, exec, m8]

theorem m8_halt_iff (n : Nat) :
    m8 (cfg m8 n).q (cfg m8 n).read = none ↔ (cfg m8 n).q = H ∧ (cfg m8 n).read = true := by
  have h := m8_live_state n
  cases q : (cfg m8 n).q <;> cases s : (cfg m8 n).read <;> simp_all [m8]

/-- Any interval containing the final ones covers every head position from blank through H1. -/
theorem m8_historical_span {n : Nat} (halt : m8 (cfg m8 n).q (cfg m8 n).read = none)
    {lo hi : Int} (cover : ∀ x, Marked (cfg m8 n) x → lo ≤ x ∧ x ≤ hi) :
    ∀ i, i ≤ n → lo ≤ (cfg m8 i).pos ∧ (cfg m8 i).pos ≤ hi := by
  have ⟨l,r⟩ := endpoints_marked ((m8_halt_iff n).mp halt).2
  have hl := (cover _ l).1
  have hr := (cover _ r).2
  intro i hi'
  have h := (history m8_marksFirst m8_marksTurns n).covers i hi'
  omega

/-- Exactly n defined moves, ending at an undefined instruction. -/
structure FirstHalt (t : Table) (n : Nat) : Prop where
  before : ∀ i, i < n → t (cfg t i).q (cfg t i).read ≠ none
  halt : t (cfg t n).q (cfg t n).read = none

private theorem fixed_after {t : Table} {n : Nat} (h : t (cfg t n).q (cfg t n).read = none)
    (k : Nat) : cfg t (n+k) = cfg t n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, cfg_succ, ih, step, h]

/-- An arbitrary reached undefined slot gives a first halt with exactly the same configuration. -/
theorem first_halt_of_reached {t : Table} {j : Nat} (last : t (cfg t j).q (cfg t j).read = none) :
    ∃ n, n ≤ j ∧ FirstHalt t n ∧ cfg t n = cfg t j := by
  induction j with
  | zero => exact ⟨0, Nat.le_refl _, ⟨fun _ h => by omega, last⟩, rfl⟩
  | succ j ih =>
    by_cases h : t (cfg t j).q (cfg t j).read = none
    · obtain ⟨n,hn,first,e⟩ := ih h
      exact ⟨n, by omega, first, e.trans (fixed_after h 1).symm⟩
    · refine ⟨j+1, Nat.le_refl _, ⟨?_, last⟩, rfl⟩
      intro i hi halt
      have e := fixed_after halt (j-i)
      rw [show i + (j-i) = j by omega] at e
      exact h (e ▸ halt)

/-- Explicitly count H1 as a final write-one, move-right instruction into Z. -/
def m8Z : Table
  | H,true => some ⟨true,true,Z⟩
  | q,s => m8 q s

private theorem agree_defined {q s} (h : m8 q s ≠ none) : m8Z q s = m8 q s := by
  cases q <;> cases s <;> simp_all [m8Z,m8]

theorem counted_prefix {n : Nat} (h : FirstHalt m8 n) (i : Nat) (hi : i ≤ n) :
    cfg m8Z i = cfg m8 i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cfg_succ, cfg_succ, ih (by omega)]
    simp only [step, agree_defined (h.before i (by omega))]

private theorem enters_H {q s a} (ha : m8 q s = some a) (dest : a.dest = H) :
    a = ⟨true,false,H⟩ := by
  cases q <;> cases s <;> simp [m8] at ha <;> subst a <;> simp_all

/-- H is entered from its right. The explicit final move retraces that last visit. -/
theorem prehalt_predecessor {n : Nat} (h : FirstHalt m8 n) :
    ∃ k, n = k + 1 ∧ (cfg m8 n).pos + 1 = (cfg m8 k).pos ∧ (cfg m8 n).right ≠ [] := by
  have hH := ((m8_halt_iff n).mp h.halt).1
  cases n with
  | zero => contradiction
  | succ k =>
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (h.before k (by omega))
    have dest : (exec a (cfg m8 k)).q = a.dest := by cases hd : a.right <;> simp [exec,hd]
    rw [cfg_succ, step, ha] at hH
    obtain rfl := enters_H ha (dest.symm.trans hH)
    refine ⟨k, rfl, ?_⟩
    simp [cfg_succ, step, ha, exec, pushCell]

/-- The counted halt rewrites the scanned one, takes one step, and leaves both spans equal. -/
theorem counted_halt {n : Nat} (h : FirstHalt m8 n) :
    let c := cfg m8 n
    let z := cfg m8Z (n+1)
    c.read = true ∧ z = exec ⟨true,true,Z⟩ c ∧ z.q = Z ∧
    leftEnd z = leftEnd c ∧ rightEnd z = rightEnd c ∧
    ∃ k, n = k+1 ∧ z.pos = (cfg m8 k).pos := by
  obtain ⟨q,b⟩ := (m8_halt_iff n).mp h.halt
  obtain ⟨k,hk,hpos,hr⟩ := prehalt_predecessor h
  have hz : cfg m8Z (n+1) = exec ⟨true,true,Z⟩ (cfg m8 n) := by
    rw [cfg_succ, counted_prefix h _ (Nat.le_refl _)]
    simp [step,q,b,m8Z]
  refine ⟨b, hz, by rw [hz]; rfl, ?_, ?_, ⟨k,hk,by rw [hz]; exact hpos⟩⟩
  · rw [hz]
    cases hl : (cfg m8 n).left <;> simp [leftEnd,exec,pushCell,hl] <;> omega
  · rw [hz]
    cases hr' : (cfg m8 n).right <;> simp_all [rightEnd,exec] <;> omega

theorem counted_first_halt {n : Nat} (h : FirstHalt m8 n) : FirstHalt m8Z (n+1) := by
  constructor
  · intro i hi
    rw [counted_prefix h i (by omega)]
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with lt | rfl
    · rw [agree_defined (h.before i lt)]
      exact h.before i lt
    · have ⟨q,b⟩ := (m8_halt_iff i).mp h.halt
      simp [q,b,m8Z]
  · rw [(counted_halt h).2.2.1]
    cases (cfg m8Z (n+1)).read <;> rfl

#print axioms history
#print axioms m8_historical_span
#print axioms counted_halt
end M8Span
