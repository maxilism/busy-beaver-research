-- maxilism | CC BY 4.0 for original contributions
import TM

/- A finite transition table on a two-way infinite tape. State and symbol
   indices start at 0. `none` halts. The transition entering it counts.
   A halt's write and move fields are immaterial to step counts. -/
namespace TM

abbrev Physical (n k : Nat) := Fin n → Fin k → Fin k × Bool × Option (Fin n)

structure Instant (n k : Nat) where
  state : Fin n
  pos : Int
  tape : Int → Fin k

variable {n k s t : Nat} {P : Physical n k} {M : Machine}

def Instant.move (a : Instant n k) (y : Fin k) (b : Bool) (q : Fin n) : Instant n k :=
  ⟨q, if b then a.pos+1 else a.pos-1, fun x => if x = a.pos then y else a.tape x⟩

def Physical.StopsAt (P : Physical n k) : Nat → Instant n k → Prop
  | 0, _ => False
  | s+1, a =>
    let (y,b,q) := P a.state (a.tape a.pos)
    match q with
    | none => s = 0
    | some t => Physical.StopsAt P s (a.move y b t)

def Physical.Halts (P : Physical n k) (s : Nat) : Prop :=
  ∃ (q : Fin n) (z : Fin k), q.val = 0 ∧ z.val = 0 ∧ P.StopsAt s ⟨q,0,fun _ => z⟩

theorem Physical.StopsAt.unique {a : Instant n k}
    (h : P.StopsAt s a) (h' : P.StopsAt t a) : s = t := by
  induction s generalizing t a with
  | zero => exact False.elim h
  | succ s ih =>
    cases t with
    | zero => exact False.elim h'
    | succ t =>
      obtain ⟨y,b,q,eq⟩ : ∃ y b q, P a.state (a.tape a.pos) = (y,b,q) := by
        exact ⟨_,_,_,rfl⟩
      rw [Physical.StopsAt,eq] at h h'
      cases q with
      | none => exact congrArg Nat.succ ((show s = 0 from h).trans (show t = 0 from h').symm)
      | some q => exact congrArg Nat.succ (ih h h')

theorem Physical.Halts.unique (h : P.Halts s) (h' : P.Halts t) : s = t := by
  obtain ⟨q,z,hq,hz,u⟩ := h
  obtain ⟨q',z',hq',hz',v⟩ := h'
  have eq : q = q' := Fin.ext (hq.trans hq'.symm)
  have ez : z = z' := Fin.ext (hz.trans hz'.symm)
  subst q' z'
  exact u.unique v

def Size.physical (h : Size M n k) : Physical n k := fun q x =>
  let cmd := M q x
  (⟨cmd.1, (h.2.2.2 q x).1⟩, cmd.2.1,
   if hq : cmd.2.2 < n then some ⟨cmd.2.2,hq⟩ else none)
end TM

namespace TM
variable {n k s t : Nat} {P : Physical n k} {M : Machine} {c : Cfg} {a : Instant n k}

private def scan : W → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: w, i+1 => scan w i

private theorem scan_push (x : Nat) (w : W) (i : Nat) : scan (push x w) i = scan (x::w) i := by
  cases w <;> cases x <;> cases i <;> rfl

private theorem scan_tail (w : W) (i : Nat) : scan w.tail i = scan w (i+1) := by
  cases w <;> rfl

private theorem scan_head (w : W) : w.headD 0 = scan w 0 := by
  cases w <;> rfl

private structure Agree (c : Cfg) (a : Instant n k) : Prop where
  state : c.q = a.state.val
  head : c.h = (a.tape a.pos).val
  left (i : Nat) : scan c.l i = (a.tape (a.pos-1-i)).val
  right (i : Nat) : scan c.r i = (a.tape (a.pos+1+i)).val

private theorem Agree.move {y : Fin k} {b : Bool} {q : Fin n}
    (ha : Agree c a) (h : M c.q c.h = (y.val,b,q.val)) :
    Agree (step M c) (a.move y b q) := by
  cases b <;> simp only [step,h,Instant.move,Bool.false_eq_true,↓reduceIte]
  · constructor
    · rfl
    · change c.l.headD 0 = (if a.pos-1 = a.pos then y else a.tape (a.pos-1)).val
      rw [ite_eq_right (by omega),scan_head,ha.left]
      simp
    · intro i
      change scan c.l.tail i = (if a.pos-1-1-i = a.pos then y else a.tape (a.pos-1-1-i)).val
      rw [ite_eq_right (by omega),scan_tail,ha.left]
      rw [show a.pos-1-1-i = a.pos-1-↑(i+1) by omega]
    · intro i
      change scan (push y.val c.r) i = (if a.pos-1+1+i = a.pos then y else a.tape (a.pos-1+1+i)).val
      rw [scan_push]
      cases i with
      | zero => rw [ite_eq_left (by omega)]; rfl
      | succ i =>
        rw [ite_eq_right (by omega),scan,ha.right]
        rw [show a.pos-1+1+↑(i+1) = a.pos+1+i by omega]
  · constructor
    · rfl
    · change c.r.headD 0 = (if a.pos+1 = a.pos then y else a.tape (a.pos+1)).val
      rw [ite_eq_right (by omega),scan_head,ha.right]
      simp
    · intro i
      change scan (push y.val c.l) i = (if a.pos+1-1-i = a.pos then y else a.tape (a.pos+1-1-i)).val
      rw [scan_push]
      cases i with
      | zero => rw [ite_eq_left (by omega)]; rfl
      | succ i =>
        rw [ite_eq_right (by omega),scan,ha.left]
        rw [show a.pos+1-1-↑(i+1) = a.pos-1-i by omega]
    · intro i
      change scan c.r.tail i = (if a.pos+1+1+i = a.pos then y else a.tape (a.pos+1+1+i)).val
      rw [ite_eq_right (by omega),scan_tail,ha.right]
      rw [show a.pos+1+1+i = a.pos+1+↑(i+1) by omega]

private def AtTime (M : Machine) (s : Nat) (c : Cfg) : Prop :=
  ∃ d, Runs M s c d ∧ d.q = Z

private theorem at_zero : AtTime M 0 c ↔ c.q = Z := by
  constructor
  · rintro ⟨d,u,h⟩
    cases u
    exact h
  · exact fun h => ⟨c,Runs.nil _,h⟩

private theorem at_succ (hc : c.q ≠ Z) : AtTime M (s+1) c ↔ AtTime M s (step M c) := by
  constructor
  · rintro ⟨d,u,h⟩
    cases u with
    | cons _ v => exact ⟨d,v,h⟩
  · rintro ⟨d,v,h⟩
    exact ⟨d,Runs.cons hc v,h⟩

private theorem at_halt (hc : c.q = Z) : AtTime M s c ↔ s = 0 := by
  cases s with
  | zero => exact iff_of_true (at_zero.mpr hc) rfl
  | succ s =>
    constructor
    · rintro ⟨d,u,h⟩
      cases u with
      | cons h' _ => contradiction
    · intro h; contradiction

private theorem step_state : (step M c).q = (M c.q c.h).2.2 := by
  unfold step
  split
  rename_i he
  rw [he]
  split <;> rfl

private theorem Size.stopsAt_iff (h : Size M n k) (s : Nat) (ha : Agree c a) :
    h.physical.StopsAt s a ↔ AtTime M s c := by
  induction s generalizing c a with
  | zero =>
    have hl := Nat.lt_of_lt_of_le a.state.isLt h.2.1
    rw [Physical.StopsAt,at_zero,ha.state]
    exact iff_of_false id (Nat.ne_of_lt hl)
  | succ s ih =>
    have hc : c.q ≠ Z := by rw [ha.state]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le a.state.isLt h.2.1)
    rw [at_succ hc, Physical.StopsAt, Size.physical]
    by_cases hq : (M a.state (a.tape a.pos)).2.2 < n
    · simp only [dite_eq_left hq]
      apply ih
      apply ha.move
      rw [ha.state,ha.head]
    · have hz : (step M c).q = Z := by
        rw [step_state,ha.state,ha.head]
        exact (h.2.2.2 a.state (a.tape a.pos)).2.resolve_left hq
      simp only [dite_eq_right hq, at_halt hz]

theorem Size.halts_iff (h : Size M n k) (s : Nat) : h.physical.Halts s ↔ Halts M s := by
  constructor
  · rintro ⟨q,z,hq,hz,v⟩
    have hi : Agree blank (⟨q,0,fun _ => z⟩ : Instant n k) :=
      ⟨hq.symm,hz.symm,fun _ => hz.symm,fun _ => hz.symm⟩
    exact (h.stopsAt_iff s hi).mp v
  · intro v
    let q : Fin n := ⟨0,h.1⟩
    let z : Fin k := ⟨0,h.2.2.1⟩
    have hi : Agree blank (⟨q,0,fun _ => z⟩ : Instant n k) :=
      ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩
    exact ⟨q,z,rfl,rfl,(h.stopsAt_iff s hi).mpr v⟩

end TM

#print axioms TM.Physical.StopsAt.unique
#print axioms TM.Physical.Halts.unique
#print axioms TM.Size.halts_iff
