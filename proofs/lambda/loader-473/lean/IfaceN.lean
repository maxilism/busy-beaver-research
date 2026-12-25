-- maxilism | CC BY 4.0
import FValueN

/-! The main induction over `DoneN`, with the specifications of the three loops as parameters (`realizesN`). FLoops
    instantiates them with the specifications of the 473-bit term. A pair has two cases. If it is rejected (`Rejects`),
    the accumulator m becomes m^n. Otherwise it is legal (`Safe`, sum 2*birth), and the return runs on the table copied
    with multiplier n and is entered with the accumulator m. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Free

/-- What a task computes, given the term's specifications of the three loops. -/
def CorrectN (val : JT → Nat → Nat → Nat → Prop) (outer : JT → Nat → Nat → JT → Nat → Prop)
    (inner : JT → Nat → Nat → J → JT → Nat → Prop) : TaskN → Nat → Prop
  | .main W m h, y => val W m h y
  | .outer W n m V, y => outer W n m V y
  | .inner W n m r ts, y => inner W n m r ts y

theorem realizesN {val : JT → Nat → Nat → Nat → Prop} {outer : JT → Nat → Nat → JT → Nat → Prop}
    {inner : JT → Nat → Nat → J → JT → Nat → Prop}
    (stop : ∀ {W m}, val W m 0 m)
    (main : ∀ {W n k r y}, outer W n (n^n) W r → val (addJ W n k) r k y → val W n (k+1) y)
    (outerNil : ∀ {W n m}, outer W n m [] m)
    (outerCons : ∀ {W n m r rs x y}, inner W n m r r.src x → outer W n x rs y →
      outer W n m (r::rs) y)
    (innerNil : ∀ {W n m r}, inner W n m r [] m)
    (pair : ∀ {W n m r t ts x y},
      (if Rejects r t then x = m^n else Safe r t n ∧ val (copyJ lean3 W r t n) m r.k x) →
      inner W n x r ts y → inner W n m r (t::ts) y)
    {T : TaskN} {y : Nat} (d : DoneN T y) : CorrectN val outer inner T y := by
  induction d with
  | stop => exact stop
  | main _ _ loop rest => exact main loop rest
  | outerNil => exact outerNil
  | outerCons _ _ head rest => exact outerCons head rest
  | innerNil => exact innerNil
  | skip no _ rest => exact pair (by rw [ite_eq_left no]) rest
  | call _ s _ _ head rest => exact pair (by rw [ite_eq_right (safe_not_rejects s)]; exact ⟨s,head⟩) rest
end BBZ.Free
#print axioms BBZ.Free.realizesN
