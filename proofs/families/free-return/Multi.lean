-- maxilism | CC BY 4.0 for original contributions
-- Free Return by hzyhhzy.
import BusyBeaver

set_option autoImplicit false

/- Generic bridge: a rule on natural-number streams, with an optional startup computed on two
   radix-8 packed halves, to a finite table on a two-way infinite tape (`TM.Physical`). -/
namespace Multi

/-- Inputs state and symbol. Value `write + 8*(if right then 1 else 0) + 16*target`.
    The halt target is the number of states. -/
abbrev Rule := Nat → Nat → Nat

def cons (x : Nat) (s : Nat → Nat) : Nat → Nat
  | 0 => x
  | i+1 => s i
def tail (s : Nat → Nat) : Nat → Nat := fun i => s (i+1)

/-- Nearest cell first on both sides. `r 0` is scanned. -/
structure Cfg where
  q : Nat
  l : Nat → Nat
  r : Nat → Nat

def step (a : Rule) (c : Cfg) : Cfg :=
  let x := a c.q (c.r 0)
  if x/8%2 = 1 then ⟨x/16, cons (x%8) c.l, tail c.r⟩
  else ⟨x/16, tail c.l, cons (c.l 0) (cons (x%8) (tail c.r))⟩

/-- Halts at transition s exactly. The transition entering the halt counts. -/
def Halts (a : Rule) (n : Nat) : Nat → Cfg → Prop
  | 0, c => c.q = n
  | s+1, c => c.q < n ∧ Halts a n s (step a c)

/-- Radix-8 digits, units first. -/
def digits (m : Nat) : Nat → Nat
  | 0 => m%8
  | i+1 => digits (m/8) i

/-- Every write is a symbol, and every target is a state or the halt. Decidable. -/
abbrev Bounded (n k : Nat) (a : Rule) : Prop :=
  ∀ q : Fin n, ∀ b : Fin k, a q.val b.val % 8 < k ∧ a q.val b.val / 16 ≤ n

def table (n k : Nat) (a : Rule) (h : Bounded n k a) : TM.Physical n k := fun q b =>
  (⟨a q.val b.val % 8, (h q b).1⟩, decide (a q.val b.val / 8 % 2 = 1),
   if t : a q.val b.val / 16 < n then some ⟨a q.val b.val / 16, t⟩ else none)

/-! ### Streams to the physical tape -/
variable {n k : Nat} {a : Rule}

def view (c : TM.Instant n k) : Cfg :=
  ⟨c.state.val, fun i => (c.tape (c.pos-1-i)).val, fun i => (c.tape (c.pos+i)).val⟩

theorem view_step (h : Bounded n k a) (c : TM.Instant n k)
    (t : a c.state.val (c.tape c.pos).val / 16 < n) :
    view (c.move ⟨a c.state.val (c.tape c.pos).val % 8, (h c.state (c.tape c.pos)).1⟩
      (decide (a c.state.val (c.tape c.pos).val / 8 % 2 = 1))
      ⟨a c.state.val (c.tape c.pos).val / 16, t⟩) = step a (view c) := by
  obtain ⟨q,p,u⟩ := c
  have h0 : u (p + ((0:Nat):Int)) = u p := by simp
  simp only [TM.Instant.move,view,step,h0]
  by_cases d : a q.val (u p).val / 8 % 2 = 1
  · simp only [d, decide_true, ite_true]
    congr 1 <;> funext i
    · cases i with
      | zero => simp [cons]
      | succ i =>
        simp only [cons]
        rw [ite_eq_right (by omega)]; congr 2; omega
    · simp only [tail]
      rw [ite_eq_right (by omega)]; congr 2; omega
  · simp only [d, decide_false, Bool.false_eq_true, ite_false]
    congr 1 <;> funext i
    · simp only [tail]
      rw [ite_eq_right (by omega)]; congr 2; omega
    · rcases i with _ | _ | i
      · simp only [cons]
        rw [ite_eq_right (by omega)]; congr 2
      · simp only [cons]
        rw [ite_eq_left (by omega)]
      · simp only [cons,tail]
        rw [ite_eq_right (by omega)]; congr 2; omega

theorem stops (h : Bounded n k a) {s : Nat} : ∀ {c : TM.Instant n k},
    Halts a n s (view c) → (table n k a h).StopsAt s c := by
  induction s with
  | zero =>
    intro c p
    have e : c.state.val = n := p
    have := c.state.isLt
    omega
  | succ s ih =>
    intro c p
    have p2 : Halts a n s (step a (view c)) := p.2
    rw [TM.Physical.StopsAt]
    by_cases t : a c.state.val (c.tape c.pos).val / 16 < n
    · simp only [table, dite_eq_left t]
      apply ih
      rw [view_step h c t]
      exact p2
    · simp only [table, dite_eq_right t]
      have b := (h c.state (c.tape c.pos)).2
      have e : (step a (view c)).q = a c.state.val (c.tape c.pos).val / 16 := by
        have h0 : c.tape (c.pos + ((0:Nat):Int)) = c.tape c.pos := by simp
        simp only [step,view,h0]
        split <;> rfl
      cases s with
      | zero => rfl
      | succ s =>
        have := p2.1
        omega

/-- Interface 1. A halting stream run from blank is a halting run of the table. -/
theorem physical (h : Bounded n k a) (hn : 0 < n) (hk : 0 < k) {s : Nat}
    (p : Halts a n s ⟨0,fun _ => 0,fun _ => 0⟩) : (table n k a h).Halts s :=
  ⟨⟨0,hn⟩,⟨0,hk⟩,rfl,rfl,stops h (c := ⟨⟨0,hn⟩,0,fun _ => ⟨0,hk⟩⟩) p⟩

/-! ### Packed halves -/
/-- Cells left of the head and cells from the head on, in radix 8, nearest cell in the units. -/
structure Pack where
  q : Nat
  l : Nat
  r : Nat
deriving DecidableEq

def next (a : Rule) (n : Nat) (c : Pack) : Pack :=
  if c.q = n then c else
  let x := a c.q (c.r % 8)
  if x/8%2 = 1 then ⟨x/16, 8*c.l + x%8, c.r/8⟩
  else ⟨x/16, c.l/8, 8*(8*(c.r/8) + x%8) + c.l%8⟩

def iter (a : Rule) (n : Nat) : Nat → Pack → Pack
  | 0, c => c
  | m+1, c => iter a n m (next a n c)

theorem iter_add (a : Rule) (n i j : Nat) (c : Pack) :
    iter a n (i+j) c = iter a n j (iter a n i c) := by
  induction i generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem iter_halt (a : Rule) (n m : Nat) {c : Pack} (h : c.q = n) : iter a n m c = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : next a n c = c := by rw [next, ite_eq_left h]
    rw [iter,e]; exact ih

theorem digits_cons (m : Nat) {w : Nat} (h : w < 8) : digits (8*m+w) = cons w (digits m) := by
  funext i
  cases i with
  | zero => show (8*m+w)%8 = w; omega
  | succ i =>
    show digits ((8*m+w)/8) i = digits m i
    rw [show (8*m+w)/8 = m by omega]

theorem digits_tail (m : Nat) : tail (digits m) = digits (m/8) := rfl

theorem digits_zero : digits 0 = fun _ => 0 := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => show digits (0/8) i = 0; rw [Nat.zero_div]; exact ih

def Pack.view (c : Pack) : Cfg := ⟨c.q, digits c.l, digits c.r⟩

theorem next_view (a : Rule) (n : Nat) (c : Pack) (h : c.q ≠ n) :
    (next a n c).view = step a c.view := by
  have w (x : Nat) : x%8 < 8 := Nat.mod_lt _ (by decide)
  have r0 : digits c.r 0 = c.r%8 := rfl
  have l0 : digits c.l 0 = c.l%8 := rfl
  rw [next, ite_eq_right h]
  simp only [step,Pack.view,r0,l0]
  by_cases d : a c.q (c.r%8) / 8 % 2 = 1
  · simp only [d, ite_true, digits_cons _ (w _), digits_tail]
  · simp only [d, ite_false, digits_cons _ (w _), digits_tail]

/-- All cells are symbols and the state is a state or the halt. -/
def Good (n k : Nat) (c : Cfg) : Prop := c.q ≤ n ∧ (∀ i, c.l i < k) ∧ ∀ i, c.r i < k

theorem cons_lt {x : Nat} {s : Nat → Nat} (hx : x < k) (hs : ∀ i, s i < k) :
    ∀ i, cons x s i < k := by
  intro i
  cases i with
  | zero => exact hx
  | succ i => exact hs i

theorem Good.step (h : Bounded n k a) {c : Cfg} (g : Good n k c) (hq : c.q < n) :
    Good n k (step a c) := by
  obtain ⟨_,gl,gr⟩ := g
  have b : a c.q (c.r 0) % 8 < k ∧ a c.q (c.r 0) / 16 ≤ n := h ⟨c.q,hq⟩ ⟨c.r 0,gr 0⟩
  simp only [Multi.step]
  split
  · exact ⟨b.2, cons_lt b.1 gl, fun i => gr (i+1)⟩
  · exact ⟨b.2, fun i => gl (i+1), cons_lt (gl 0) (cons_lt b.1 fun i => gr (i+1))⟩

theorem prepend (h : Bounded n k a) {s : Nat} {d : Pack} (hd : d.q < n)
    (p : Halts a n s d.view) (m : Nat) : ∀ {c : Pack}, Good n k c.view →
    iter a n m c = d → Halts a n (m+s) c.view := by
  induction m with
  | zero => intro c _ e; rw [Nat.zero_add]; have e : c = d := e; rw [e]; exact p
  | succ m ih =>
    intro c g e
    have ne : c.q ≠ n := by
      intro z
      rw [iter_halt a n (m+1) z] at e
      rw [e] at z
      omega
    have lt : c.q < n := Nat.lt_of_le_of_ne g.1 ne
    have g' : Good n k (next a n c).view := by rw [next_view a n c ne]; exact g.step h lt
    have u := ih g' e
    rw [next_view a n c ne] at u
    rw [Nat.succ_add]
    exact ⟨lt,u⟩

/-- Interface 2. Packed startup from blank, then a halting stream run from the entry. -/
theorem startup (h : Bounded n k a) (hn : 0 < n) (hk : 0 < k) {m s q l r : Nat}
    (e : iter a n m ⟨0,0,0⟩ = ⟨q,l,r⟩) (hq : q < n)
    (p : Halts a n s ⟨q,digits l,digits r⟩) : (table n k a h).Halts (m+s) := by
  have v : (Pack.mk 0 0 0).view = ⟨0,fun _ => 0,fun _ => 0⟩ := by
    simp only [Pack.view,digits_zero]
  have g : Good n k (Pack.mk 0 0 0).view := by
    rw [v]; exact ⟨Nat.zero_le _,fun _ => hk,fun _ => hk⟩
  have u := prepend h (d := ⟨q,l,r⟩) hq p m g e
  rw [v] at u
  exact physical h hn hk u

/-- Interface 3. The same run bounds the maximum for this class. -/
theorem startup_bb (h : Bounded n k a) (hn : 0 < n) (hk : 0 < k) {m s q l r : Nat}
    (e : iter a n m ⟨0,0,0⟩ = ⟨q,l,r⟩) (hq : q < n)
    (p : Halts a n s ⟨q,digits l,digits r⟩) : m+s ≤ LaverStacks.BB n k :=
  (LaverStacks.bb_spec n k).2 _ _ (startup h hn hk e hq p)

/-! ### Checks: the requested equations hold by definition, and a toy run uses both directions -/
section Checks
example (a : Rule) (n : Nat) (c : Cfg) : Halts a n 0 c = (c.q = n) := rfl
example (a : Rule) (n s : Nat) (c : Cfg) :
    Halts a n (s+1) c = (c.q < n ∧ Halts a n s (step a c)) := rfl
example (m : Nat) : digits m 0 = m%8 := rfl
example (m i : Nat) : digits m (i+1) = digits (m/8) i := rfl
example (a : Rule) (n m : Nat) (c : Pack) : iter a n (m+1) c = iter a n m (next a n c) := rfl

/-- 2 states, 3 symbols, halts at transition 5: 0,0→1R1; 1,0→2L0; 0,1→2L0; 1,2→0R halt. -/
private def toy : Rule
  | 0, 0 => 1+8+16*1
  | 1, 2 => 0+8+16*2
  | _, _ => 2
private theorem toy_bounded : Bounded 2 3 toy := by decide
/-- Through the bridge, splitting the run as 3+2. -/
example : (table 2 3 toy toy_bounded).Halts (3+2) :=
  startup toy_bounded (by decide) (by decide) (q := 0) (l := 0) (r := 0+8*2+64*2)
    (by decide) (by decide) ⟨by decide, by decide, by unfold Halts; decide⟩
/-- Directly in the physical semantics, without the bridge. -/
example : (table 2 3 toy toy_bounded).Halts 5 := ⟨0,0,rfl,rfl,rfl⟩
end Checks

end Multi

namespace Multi
private def digit (x : Nat) : Char := Char.ofNat (48+x)

private def label (n q : Nat) : List Char :=
  if q = n then ['Z']
  else if q < 25 then [Char.ofNat (65+q)]
  else if q < 51 then [Char.ofNat (97+(q-25))]
  else ['['] ++ (toString q).toList ++ [']']

def compact (n k : Nat) (t : TM.Physical n k) : List Char :=
  (List.finRange n).flatMap fun q =>
    (if q.val = 0 then [] else ['_']) ++
    (List.finRange k).flatMap fun b =>
      let a := t q b
      digit a.1.val :: (if a.2.1 then 'R' else 'L') ::
        label n (match a.2.2 with | none => n | some j => j.val)
end Multi
