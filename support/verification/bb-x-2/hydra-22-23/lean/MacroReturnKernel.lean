import Std

/-!
# MacroReturnKernel — Framed Turing Machine Semantics

Small checker kernel for framed, counted, nonhalting paths and explicit
writing halts (`haltLift`). A tape word starts at coordinate zero. Reads
outside the word, undefined actions, and explicit halts are disallowed in a
`Path`; a proved `Path` therefore lifts to ANY untouched exterior (`framed`).

Original Lean formalization © 2026 maxilism (CC BY 4.0).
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
  | n+1, c => (step m c).bind (run m n)
abbrev Path (m : TM) (k : Nat) (a b : C) := run m k a = some b

-- For framed halts, represent a physically halted configuration by q=m.length.
-- No such row exists: another move from it cannot succeed. Only explicit
-- writing halt actions can enter this index (invalid destinations are dropped).
def haltLift (m : TM) : TM := m.map fun row => row.map fun slot => do
  let a ← slot
  match a.next with
  | none => some { a with next := some m.length }
  | some q => if q < m.length then some a else none

theorem join {m a b c k j} (x : Path m k a b) (y : Path m j b c) : Path m (k+j) a c := by
  induction k generalizing a with
  | zero => simp [Path, run] at x; subst b; simpa using y
  | succ k ih =>
    cases e : step m a with
    | none => simp [Path, run, e] at x
    | some v => simpa [Path, Nat.succ_add, run, e] using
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
            simp [step, frame, nn, idx, List.getElem?_append_right (by omega : l.length ≤ l.length+c.h.toNat),
                  List.getElem?_append_left lt, e, er, ea, en,
                  List.set_append_right, List.set_append_left _ _ lt, Int.add_assoc]

theorem framed {m k c c'} (ok : Path m k c c') (l r : W) :
    Path m k (frame l r c) (frame l r c') := by
  induction k generalizing c with
  | zero => simp [Path, run] at ok ⊢; rw [ok]
  | succ k ih =>
    cases e : step m c with
    | none => simp [Path, run, e] at ok
    | some v => simpa [Path, run, frame1 e] using
                  (ih (c := v) (by simpa [Path, run, e] using ok))

def copies (a : W) : Nat → W
  | 0 => []
  | n+1 => a ++ copies a n
private theorem snoc (a : W) (n : Nat) : copies a (n+1) = copies a n ++ a := by
  induction n with
  | zero => simp [copies]
  | succ n ih => change a ++ copies a (n+1) = (a ++ copies a n) ++ a; rw [ih, List.append_assoc]

-- Push an unchanged finite work area through n identical blocks. Induction
-- uses ONLY the one-block path (including all writes to the work area).
theorem pushR {m q k} (h : Int) (a b carry : W)
    (one : Path m k ⟨q,h,carry++a⟩ ⟨q,(b.length : Int)+h,b++carry⟩) (n : Nat) :
    Path m (n*k) ⟨q,h,carry++copies a n⟩ ⟨q,((copies b n).length : Int)+h,copies b n++carry⟩ := by
  induction n with
  | zero => simp [Path, run, copies]
  | succ n ih =>
    have x := framed one [] (copies a n)
    have y := framed ih b []
    simp [frame, List.append_assoc] at x y
    simpa [copies, Nat.succ_mul, Nat.add_comm (n*k) k, List.append_assoc, Int.add_assoc] using join x y

theorem pushL {m q k} (h : Int) (a b carry : W)
    (one : Path m k ⟨q,(a.length : Int)+h,a++carry⟩ ⟨q,h,carry++b⟩) (n : Nat) :
    Path m (n*k) ⟨q,((copies a n).length : Int)+h,copies a n++carry⟩ ⟨q,h,carry++copies b n⟩ := by
  induction n with
  | zero => simp [Path, run, copies]
  | succ n ih =>
    have x := framed one (copies a n) []
    have y := framed ih [] b
    simp [frame, List.append_assoc] at x y
    simpa [snoc a n, snoc b n, Nat.succ_mul, Nat.add_comm (n*k) k, List.append_assoc, Int.add_assoc] using join x y

-- The head offset is relative to the beginning of the active cap (not
-- necessarily in the cap at a boundary between two phases).
def left (q : Nat) (h : Int) (l a r : W) (n : Nat) : C :=
  ⟨q,h,l ++ (copies a n ++ r)⟩
def right (q : Nat) (h : Int) (l a r : W) (n : Nat) : C :=
  ⟨q,((l.length : Int) + (copies a n).length) + h,l ++ (copies a n ++ r)⟩

theorem fixedL {m k q t h j l l'} (a r : W) (n : Nat)
    (p : Path m k ⟨q,h,l⟩ ⟨t,j,l'⟩) : Path m k (left q h l a r n) (left t j l' a r n) := by
  simpa [frame, left] using framed p [] (copies a n ++ r)
theorem fixedR {m k q t h j r r'} (l a : W) (n : Nat)
    (p : Path m k ⟨q,h,r⟩ ⟨t,j,r'⟩) : Path m k (right q h l a r n) (right t j l a r' n) := by
  simpa [frame, right, List.append_assoc] using framed p (l ++ copies a n) []

theorem slideR {m k q} (h : Int) (l a b carry r : W) (n : Nat)
    (one : Path m k ⟨q,h,carry++a⟩ ⟨q,(b.length : Int)+h,b++carry⟩) :
    Path m (n*k) (left q ((l.length : Int)+h) (l++carry) a r n) (right q h l b (carry++r) n) := by
  simpa [left, right, frame, List.append_assoc, Int.add_assoc] using framed (pushR h a b carry one n) l r

theorem slideL {m k q} (h : Int) (l a b carry r : W) (n : Nat)
    (one : Path m k ⟨q,(a.length : Int)+h,a++carry⟩ ⟨q,h,carry++b⟩) :
    Path m (n*k) (right q h l a (carry++r) n) (left q ((l.length : Int)+h) (l++carry) b r n) := by
  simpa [left, right, frame, List.append_assoc, Int.add_assoc] using framed (pushL h a b carry one n) l r

-- Unlike copies, the letters of w can vary independently. The finite
-- one-letter hypotheses include the entire work area and preserve its contents.
-- Framing the result with `framed` permits arbitrary untouched exteriors.
theorem wordSlideR {m q k} (h : Int) (carry pass : W) (f : Nat → Nat)
    (one : ∀ s ∈ pass, Path m k ⟨q,h,carry++[s]⟩ ⟨q,1+h,[f s]++carry⟩)
    (w : W) (ok : ∀ s ∈ w, s ∈ pass) :
    Path m (w.length*k) ⟨q,h,carry++w⟩ ⟨q,(w.length:Int)+h,w.map f ++carry⟩ := by
  induction w with
  | nil => simp [Path, run]
  | cons s w ih =>
    have a := framed (one s (ok s (by simp))) [] w
    have b := framed (ih (fun x hx => ok x (by simp [hx]))) [f s] []
    simp [frame] at a b
    simpa [Nat.add_mul, Nat.add_comm (w.length*k) k, Int.add_assoc, Int.add_comm, Int.add_left_comm] using join a b

theorem wordSlideL {m q k} (h : Int) (carry pass : W) (f : Nat → Nat)
    (one : ∀ s ∈ pass, Path m k ⟨q,1+h,[s]++carry⟩ ⟨q,h,carry++[f s]⟩)
    (w : W) (ok : ∀ s ∈ w, s ∈ pass) :
    Path m (w.length*k) ⟨q,(w.length:Int)+h,w++carry⟩ ⟨q,h,carry++w.map f⟩ := by
  induction w with
  | nil => simp [Path, run]
  | cons s w ih =>
    have a := framed (ih (fun x hx => ok x (by simp [hx]))) [s] []
    have b := framed (one s (ok s (by simp))) [] (w.map f)
    simp [frame] at a b
    simpa [Nat.add_mul, List.append_assoc, Int.add_assoc, Int.add_comm, Int.add_left_comm] using join a b

end MacroReturn
