import Std

/-!
# MacroReturnKernel — Framed Binary/Macro TM Kernel, `RunInBounds` & Pure `1RB`-TNF Parser

Small, zero-trust kernel for framed, counted, nonhalting (and `haltLift`-halting) Turing machine
paths. A finite word `w : W` starts at coordinate `0`. Reads outside `[0, w.length)`, undefined
actions, and explicit halts are forbidden in `Path m k a b`; therefore any `Path` lifts to ANY
untouched exterior `(l, r)` via `framed` and strictly stays within `[l.length, l.length + w.length)`
at every intermediate step (`framed_runInBounds`).

Also includes a pure, total Lean 4 `1RB`-TNF table parser (`parseTM`) and well-formedness checkers
so canonical `1RB`-TNF strings are verified verbatim inside the Lean 4 kernel.

Original Lean 4 formalization © 2026 maxilism (CC BY 4.0).
-/

namespace MacroReturn

abbrev W := List Nat

structure Act where
  write : Nat
  right : Bool
  next : Option Nat  -- none = explicit writing halt, distinct from a missing action
  deriving DecidableEq, Repr

abbrev TM := List (List (Option Act))

structure C where
  q : Nat
  h : Int
  w : W
  deriving DecidableEq, Repr

def step (m : TM) (c : C) : Option C := do
  if c.h < 0 then none else
    let s ← c.w[c.h.toNat]?
    let row ← m[c.q]?
    let a ← (← row[s]?)
    let q ← a.next
    return ⟨q, c.h + (if a.right then 1 else -1), c.w.set c.h.toNat a.write⟩

def run (m : TM) : Nat → C → Option C
  | 0, c => some c
  | n + 1, c => (step m c).bind (run m n)

abbrev Path (m : TM) (k : Nat) (a b : C) := run m k a = some b

/-- For framed halts, represent a physically halted configuration by `q = m.length`.
No such row exists in `haltLift m`, so no further step can succeed. Only explicit writing
halt actions (`next = none`) can enter `m.length` (invalid destinations are dropped). -/
def haltLift (m : TM) : TM := m.map fun row => row.map fun slot => do
  let a ← slot
  match a.next with
  | none => some { a with next := some m.length }
  | some q => if q < m.length then some a else none

theorem step_length {m c c'} (ok : step m c = some c') : c'.w.length = c.w.length := by
  by_cases neg : c.h < 0
  · simp [step, neg] at ok
  cases e : c.w[c.h.toNat]? with
  | none => simp [step, neg, e] at ok
  | some s =>
    simp only [step, neg, ↓reduceIte, e] at ok
    cases er : m[c.q]? with
    | none => simp [er] at ok
    | some row =>
      cases ea : row[s]? with
      | none => simp [er, ea] at ok
      | some act =>
        cases act with
        | none => simp [er, ea] at ok
        | some a =>
          cases en : a.next with
          | none => simp [er, ea, en] at ok
          | some q =>
            simp [er, ea, en] at ok
            subst c'
            simp

theorem path_length {m k c c'} (ok : Path m k c c') : c'.w.length = c.w.length := by
  induction k generalizing c with
  | zero => simp [Path, run] at ok; rw [ok]
  | succ k ih =>
    cases e : step m c with
    | none => simp [Path, run, e] at ok
    | some v =>
      have hv := ih (by simpa [Path, run, e] using ok)
      rw [hv, step_length e]

theorem join {m a b c k j} (x : Path m k a b) (y : Path m j b c) : Path m (k + j) a c := by
  induction k generalizing a with
  | zero => simp [Path, run] at x; subst b; simpa using y
  | succ k ih =>
    cases e : step m a with
    | none => simp [Path, run, e] at x
    | some v =>
      simpa [Path, Nat.succ_add, run, e] using
        (ih (a := v) (by simpa [Path, run, e] using x))

def frame (l r : W) (c : C) : C := ⟨c.q, (l.length : Int) + c.h, l ++ (c.w ++ r)⟩

private theorem frame1 {m c c'} (ok : step m c = some c') (l r : W) :
    step m (frame l r c) = some (frame l r c') := by
  by_cases neg : c.h < 0
  · simp [step, neg] at ok
  have nn : ¬ ((l.length : Int) + c.h < 0) := by omega
  have idx : ((l.length : Int) + c.h).toNat = l.length + c.h.toNat := by omega
  cases e : c.w[c.h.toNat]? with
  | none => simp [step, neg, e] at ok
  | some s =>
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    simp only [step, neg, ↓reduceIte, e] at ok
    cases er : m[c.q]? with
    | none => simp [er] at ok
    | some row =>
      cases ea : row[s]? with
      | none => simp [er, ea] at ok
      | some act =>
        cases act with
        | none => simp [er, ea] at ok
        | some a =>
          cases en : a.next with
          | none => simp [er, ea, en] at ok
          | some q =>
            simp [er, ea, en] at ok; subst c'
            simp [step, frame, nn, idx,
                  List.getElem?_append_right (by omega : l.length ≤ l.length + c.h.toNat),
                  List.getElem?_append_left lt, e, er, ea, en,
                  List.set_append_right, List.set_append_left _ _ lt, Int.add_assoc]

theorem framed {m k c c'} (ok : Path m k c c') (l r : W) :
    Path m k (frame l r c) (frame l r c') := by
  induction k generalizing c with
  | zero => simp [Path, run] at ok ⊢; rw [ok]
  | succ k ih =>
    cases e : step m c with
    | none => simp [Path, run, e] at ok
    | some v =>
      simpa [Path, run, frame1 e] using
        (ih (c := v) (by simpa [Path, run, e] using ok))

/-! ## Explicit Stepwise Spatial Bounds (`RunInBounds`) & Exterior Preservation -/

/-- `RunInBounds m lo hi k c c'` witnesses a `k`-step run from `c` to `c'` in which EVERY
intermediate tape access occurs strictly at head position `lo ≤ h < hi`. -/
def RunInBounds (m : TM) (lo hi : Int) : Nat → C → C → Prop
  | 0, c, c' => c = c'
  | n + 1, c, c' =>
    lo ≤ c.h ∧ c.h < hi ∧ ∃ v, step m c = some v ∧ RunInBounds m lo hi n v c'

theorem step_in_bounds {m c c'} (ok : step m c = some c') :
    0 ≤ c.h ∧ c.h < (c.w.length : Int) := by
  by_cases neg : c.h < 0
  · simp [step, neg] at ok
  cases e : c.w[c.h.toNat]? with
  | none => simp [step, neg, e] at ok
  | some _ =>
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    omega

theorem framed_runInBounds {m k c c'} (ok : Path m k c c') (l r : W) :
    RunInBounds m (l.length : Int) ((l.length + c.w.length : Nat) : Int) k
      (frame l r c) (frame l r c') := by
  induction k generalizing c with
  | zero =>
    simp [Path, run] at ok
    subst c'
    rfl
  | succ k ih =>
    cases e : step m c with
    | none => simp [Path, run, e] at ok
    | some v =>
      have hb := step_in_bounds e
      have hlen := step_length e
      have hrest := ih (by simpa [Path, run, e] using ok)
      rw [hlen] at hrest
      refine ⟨?_, ?_, frame l r v, frame1 e l r, hrest⟩
      · simp only [frame]; omega
      · simp only [frame]; omega

theorem runInBounds_join {m lo hi k j a b c}
    (x : RunInBounds m lo hi k a b) (y : RunInBounds m lo hi j b c) :
    RunInBounds m lo hi (k + j) a c := by
  induction k generalizing a with
  | zero =>
    simp only [RunInBounds] at x
    subst b
    simpa using y
  | succ k ih =>
    rcases x with ⟨hlo, hhi, v, hsv, hrest⟩
    rw [Nat.succ_add]
    exact ⟨hlo, hhi, v, hsv, ih hrest⟩

/-- Every cell in the left exterior `l` (indices `< l.length`) is bit-for-bit identical in
`frame l r c'`. -/
theorem frame_left_untouched (l r : W) (c : C) (i : Nat) (hi : i < l.length) :
    (frame l r c).w[i]? = l[i]? := by
  simp [frame, List.getElem?_append_left hi]

/-- Every cell in the right exterior `r` (indices `≥ l.length + c.w.length`) is bit-for-bit
identical in `frame l r c'`. -/
theorem frame_right_untouched (l r : W) (c : C) (j : Nat) :
    (frame l r c).w[l.length + c.w.length + j]? = r[j]? := by
  have h1 : l.length ≤ l.length + c.w.length + j := by omega
  have h2 : c.w.length ≤ c.w.length + j := by omega
  simp only [frame]
  rw [List.getElem?_append_right h1]
  have hsub1 : l.length + c.w.length + j - l.length = c.w.length + j := by omega
  rw [hsub1, List.getElem?_append_right h2]
  have hsub2 : c.w.length + j - c.w.length = j := by omega
  rw [hsub2]

/-! ## Inductive Word/Block Repetition & Sliding Lemmas -/

def copies (a : W) : Nat → W
  | 0 => []
  | n + 1 => a ++ copies a n

theorem copies_length (a : W) (n : Nat) : (copies a n).length = n * a.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem copies_snoc (a : W) (n : Nat) : copies a (n + 1) = copies a n ++ a := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change a ++ copies a (n + 1) = (a ++ copies a n) ++ a
    rw [ih, List.append_assoc]

theorem copies_reverse (a : W) (n : Nat) : (copies a n).reverse = copies a.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies, List.reverse_append, ih, ← copies_snoc]

theorem pushR {m q k} (h : Int) (a b carry : W)
    (one : Path m k ⟨q, h, carry ++ a⟩ ⟨q, (b.length : Int) + h, b ++ carry⟩) (n : Nat) :
    Path m (n * k) ⟨q, h, carry ++ copies a n⟩ ⟨q, ((copies b n).length : Int) + h, copies b n ++ carry⟩ := by
  induction n with
  | zero => simp [Path, run, copies]
  | succ n ih =>
    have x := framed one [] (copies a n)
    have y := framed ih b []
    simp [frame, List.append_assoc] at x y
    simpa [copies, Nat.succ_mul, Nat.add_comm (n * k) k, List.append_assoc, Int.add_assoc] using join x y

theorem pushL {m q k} (h : Int) (a b carry : W)
    (one : Path m k ⟨q, (a.length : Int) + h, a ++ carry⟩ ⟨q, h, carry ++ b⟩) (n : Nat) :
    Path m (n * k) ⟨q, ((copies a n).length : Int) + h, copies a n ++ carry⟩ ⟨q, h, carry ++ copies b n⟩ := by
  induction n with
  | zero => simp [Path, run, copies]
  | succ n ih =>
    have x := framed one (copies a n) []
    have y := framed ih [] b
    simp [frame, List.append_assoc] at x y
    simpa [copies_snoc a n, copies_snoc b n, Nat.succ_mul, Nat.add_comm (n * k) k, List.append_assoc, Int.add_assoc] using join x y

def left (q : Nat) (h : Int) (l a r : W) (n : Nat) : C :=
  ⟨q, h, l ++ (copies a n ++ r)⟩

def right (q : Nat) (h : Int) (l a r : W) (n : Nat) : C :=
  ⟨q, ((l.length : Int) + (copies a n).length) + h, l ++ (copies a n ++ r)⟩

theorem fixedL {m k q t h j l l'} (a r : W) (n : Nat)
    (p : Path m k ⟨q, h, l⟩ ⟨t, j, l'⟩) : Path m k (left q h l a r n) (left t j l' a r n) := by
  simpa [frame, left] using framed p [] (copies a n ++ r)

theorem fixedR {m k q t h j r r'} (l a : W) (n : Nat)
    (p : Path m k ⟨q, h, r⟩ ⟨t, j, r'⟩) : Path m k (right q h l a r n) (right t j l a r' n) := by
  simpa [frame, right, List.append_assoc] using framed p (l ++ copies a n) []

theorem slideR {m k q} (h : Int) (l a b carry r : W) (n : Nat)
    (one : Path m k ⟨q, h, carry ++ a⟩ ⟨q, (b.length : Int) + h, b ++ carry⟩) :
    Path m (n * k) (left q ((l.length : Int) + h) (l ++ carry) a r n) (right q h l b (carry ++ r) n) := by
  simpa [left, right, frame, List.append_assoc, Int.add_assoc] using framed (pushR h a b carry one n) l r

theorem slideL {m k q} (h : Int) (l a b carry r : W) (n : Nat)
    (one : Path m k ⟨q, (a.length : Int) + h, a ++ carry⟩ ⟨q, h, carry ++ b⟩) :
    Path m (n * k) (right q h l a (carry ++ r) n) (left q ((l.length : Int) + h) (l ++ carry) b r n) := by
  simpa [left, right, frame, List.append_assoc, Int.add_assoc] using framed (pushL h a b carry one n) l r

/-! ## Pure Lean 4 `1RB`-TNF Canonical Table Parser & Well-Formedness Checkers -/

/-- Parse a Busy Beaver state label (`A..Y` -> `0..24`, `Z` -> halt `none`, `a..z` -> `25..50`). -/
def parseDestChar (c : Char) : Option (Option Nat) :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 89 then some (some (n - 65))       -- 'A'..'Y' => 0..24
  else if n = 90 then some none                        -- 'Z' => HALT
  else if 97 ≤ n ∧ n ≤ 122 then some (some (n - 72))   -- 'a'..'z' => 25..50
  else none

def parseWriteChar (c : Char) : Option Nat :=
  if c = '0' then some 0
  else if c = '1' then some 1
  else none

def parseDirChar (c : Char) : Option Bool :=
  if c = 'R' then some true
  else if c = 'L' then some false
  else none

def parseActChars (c0 c1 c2 : Char) : Option Act := do
  let w ← parseWriteChar c0
  let r ← parseDirChar c1
  let nxt ← parseDestChar c2
  return ⟨w, r, nxt⟩

def parseRowChars : List Char → Option (List (Option Act))
  | [a0, a1, a2, b0, b1, b2] => do
      let act0 ← parseActChars a0 a1 a2
      let act1 ← parseActChars b0 b1 b2
      return [some act0, some act1]
  | _ => none

def splitChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
    | [] => (cur.reverse :: acc).reverse
    | c :: rest =>
      if c = sep then go [] (cur.reverse :: acc) rest
      else go (c :: cur) acc rest
  go [] [] cs

/-- Parse a canonical Busy Beaver binary transition string (rows separated by `'_'`). -/
def parseTM (s : String) : Option TM :=
  let rec parseRows : List (List Char) → Option TM
    | [] => some []
    | r :: rs => do
        let row ← parseRowChars r
        let rest ← parseRows rs
        return row :: rest
  parseRows (splitChar '_' s.toList)

/-- Unwrap `parseTM s`, returning `[]` on parse error (all champions prove `parseTM s = some m`). -/
def parseTM! (s : String) : TM :=
  (parseTM s).getD []

/-- Every row has length 2, every slot is defined, writes are binary (`0` or `1`), and every
non-halt transition targets a valid state `< m.length`. -/
def wellFormedBinaryTM (m : TM) : Bool :=
  !m.isEmpty &&
  m.all fun row =>
    row.length == 2 && row.all fun o =>
      match o with
      | none => false
      | some a =>
        (a.write == 0 || a.write == 1) &&
        match a.next with
        | none => true
        | some q => q < m.length

/-- Canonical `1RB` start check: state `0` (`A`) on symbol `0` executes `1RB`. -/
def startsWith1RB (m : TM) : Bool :=
  match m[0]? with
  | some (some a :: _) => a == ⟨1, true, some 1⟩
  | _ => false

/-- Exact list of all explicit halt slots `(state, readSym, writeSym, dirRight)` in `m`. -/
def haltSlots (m : TM) : List (Nat × Nat × Nat × Bool) :=
  (List.range m.length).flatMap fun q =>
    match m[q]? with
    | none => []
    | some row =>
      (List.range row.length).flatMap fun s =>
        match row[s]? with
        | some (some a) => if a.next.isNone then [(q, s, a.write, a.right)] else []
        | _ => []

/-- Exact count of explicit halt transitions in `m`. -/
def countHalts (m : TM) : Nat := (haltSlots m).length

end MacroReturn
