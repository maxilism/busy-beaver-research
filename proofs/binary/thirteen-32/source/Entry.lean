-- maxilism | CC BY 4.0
import Absolute33b

namespace Deep.Seed
open SafeL
open SafeL.HotB.Transfer33b (Board anchor paint left_tape right_tape current blankBoard OnesAt)
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Table := Nat → Nat → Option (Nat × Bool × Nat)

def next (t : Table) (a : Board) : Option Board :=
  match t a.q (a.tape a.x) with
  | none => none
  | some (w,d,q) => some ⟨q, (if d then a.x+1 else a.x-1), paint a.tape a.x w⟩

inductive Walk (t : Table) : Nat → Board → Board → Prop where
  | refl (a) : Walk t 0 a a
  | cons {n : Nat} {a b c : Board} (e : next t a = some b) (h : Walk t n b c) :
      Walk t (n+1) a c

variable {t : Table}

theorem Walk.join {n m : Nat} {a b c : Board} (h : Walk t n a b)
    (g : Walk t m b c) : Walk t (n+m) a c := by
  induction h with
  | refl => simpa only [Nat.zero_add] using g
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih g)

theorem Walk.unique {n m : Nat} {a b c : Board} (h : Walk t n a b)
    (g : Walk t m a c) (hb : next t b = none) (hc : next t c = none) :
    n = m ∧ b = c := by
  induction h generalizing m with
  | refl =>
    cases g with
    | refl => exact ⟨rfl,rfl⟩
    | cons e _ => rw [hb] at e; contradiction
  | cons e _ ih =>
    cases g with
    | refl => rw [hc] at e; contradiction
    | cons f j =>
      rw [e] at f
      cases Option.some.inj f
      obtain ⟨rfl,rfl⟩ := ih j hb
      exact ⟨rfl,rfl⟩

def covers (a : Board) (n : Nat) : Prop :=
  ∀ s : List Int, s.Nodup → (∀ x ∈ s, a.tape x = 1) → s.length ≤ n

theorem nextBound {n : Nat} {a b : Board} (h : covers a n) (v : next t a = some b) :
    covers b (n+1) := by
  unfold next at v
  cases e : t a.q (a.tape a.x) with
  | none => rw [e] at v; contradiction
  | some y =>
    obtain ⟨w,d,q⟩ := y
    rw [e] at v
    cases v
    intro s nd cell
    have j := h (s.erase a.x) (nd.erase a.x) (by
      intro x f
      obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp f
      have := cell x mem
      simpa only [paint, if_neg ne] using this)
    by_cases hx : a.x ∈ s
    · rw [List.length_erase_of_mem hx] at j
      omega
    · rw [List.erase_of_not_mem hx] at j
      omega

theorem walkBound {n k : Nat} {a b : Board} (p : Walk t n a b) (h : covers a k) :
    covers b (k+n) := by
  induction p generalizing k with
  | refl => exact h
  | @cons n a b c e _ ih =>
    rw [show k+(n+1)=k+1+n by omega]
    exact ih (nextBound h e)

theorem scoreBound {n k : Nat} {b : Board} (w : Walk t n blankBoard b)
    (score : OnesAt b k) : k ≤ n := by
  obtain ⟨xs,nd,len,mem⟩ := score
  have z : covers blankBoard 0 := by
    intro ys _ cell
    cases ys with
    | nil => exact Nat.le_refl _
    | cons a l => exact (Nat.zero_ne_one (cell a (by simp))).elim
  have bound := walkBound w z xs nd (fun x hx => (mem x).mp hx)
  omega

def step (t : Table) (c : Cfg) : Option Cfg :=
  match t c.q (c.r.headD 0) with
  | none => none
  | some (w,true,q) => some (R q (w::c.l) c.r.tail)
  | some (w,false,q) => some (L q c.l (w::c.r.tail))

theorem coordinate {c d : Cfg} (h : step t c = some d) (x : Int) :
    ∃ y, next t (anchor x c) = some (anchor y d) := by
  unfold step at h
  cases v : t c.q (c.r.headD 0) with
  | none => rw [v] at h; contradiction
  | some a =>
    obtain ⟨w,b,q⟩ := a
    rw [v] at h
    cases b <;> cases h
    · refine ⟨x-1,?_⟩
      simp only [next,anchor,current,v,left_tape]
      rfl
    · refine ⟨x+1,?_⟩
      simp only [next,anchor,current,v,right_tape]
      rfl

def Reach (t : Table) (n : Nat) (a b : Cfg) : Prop :=
  ∀ x, ∃ y, Walk t n (anchor x a) (anchor y b)

theorem Reach.join {n m : Nat} {a b c : Cfg} (h : Reach t n a b)
    (g : Reach t m b c) : Reach t (n+m) a c := by
  intro x
  obtain ⟨y,i⟩ := h x
  obtain ⟨z,j⟩ := g y
  exact ⟨z,i.join j⟩

def sim (t : Table) : Nat → Cfg → Option Cfg
  | 0, c => some c
  | n+1, c =>
    match t c.q (c.r.headD 0) with
    | none => none
    | some (w,true,q) => sim t n (R q (w::c.l) c.r.tail)
    | some (w,false,q) => sim t n (L q c.l (w::c.r.tail))

theorem verified {n : Nat} {a b : Cfg} (h : sim t n a = some b) :
    Reach t n a b := by
  induction n generalizing a with
  | zero => rw [sim] at h; cases h; exact fun x => ⟨x,.refl _⟩
  | succ n ih =>
    have mid : ∃ c, step t a = some c ∧ sim t n c = some b := by
      rw [sim] at h
      unfold step
      cases v : t a.q (a.r.headD 0) with
      | none => rw [v] at h; contradiction
      | some y =>
        obtain ⟨w,d,q⟩ := y
        rw [v] at h
        cases d <;> exact ⟨_,rfl,h⟩
    obtain ⟨c,v,g⟩ := mid
    intro x
    obtain ⟨y,s⟩ := coordinate v x
    obtain ⟨z,j⟩ := ih g y
    exact ⟨z,.cons s j⟩

def cold (a b : Nat) := R 0 (List.replicate a 0) (List.replicate b 0)
end Deep.Seed
