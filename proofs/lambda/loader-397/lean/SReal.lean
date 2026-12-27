-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import SMove
import Schedule
/- An arena of calls whose input covers a budget and whose output fits the
   top-level result. Only the endpoints of a recovery need the anchor. -/
set_option autoImplicit false
namespace BBZ.DOne.Sched
open Driver Schedule
open Ghost (Bound emptyBound)
variable {o n m i k r j x y z h H : Nat} {A B C T P : Tab} {t s : Row} {f g : Nat → Nat}

theorem advance (ho : 2 ≤ o) (u : SweepG o k T n A m y) (f : Fuel o n) (c : Fuel o m) :
    m ≤ y ∧ Fuel o y := by
  induction A generalizing m with
  | nil => cases u; exact ⟨Nat.le_refl _,c⟩
  | cons _ _ ih =>
    cases u with
    | reject _ a =>
      have hn := f.two ho
      obtain ⟨l,b⟩ := ih a (c.raise ho (by omega))
      exact ⟨Nat.le_trans (pow_ge (c.two ho) (by omega)) l,b⟩
    | invoke _ q a =>
      obtain ⟨l,b⟩ := progress ho q c
      obtain ⟨d,e⟩ := ih a b
      exact ⟨Nat.le_trans l d,e⟩

theorem pick (ho : 2 ≤ o) (u : SweepG o k T n A m y) (f : Fuel o n) (c : Fuel o m)
    (b : t ∈ A) (p : t.f (birth o k) = birth o k) :
    ∃ l z, m ≤ l ∧ z ≤ y ∧ Fuel o l ∧ RunG o t.k (glue t.src T (rename o n t (birth o k))) l z := by
  induction A generalizing m with
  | nil => cases b
  | cons s A ih =>
    cases u with
    | reject e a =>
      rcases List.mem_cons.mp b with rfl|m
      · omega
      have hn := f.two ho
      obtain ⟨l,z,i,j⟩ := ih a (c.raise ho (by omega)) m
      exact ⟨l,z,Nat.le_trans (pow_ge (c.two ho) (by omega)) i,j⟩
    | invoke _ q a =>
      obtain ⟨l,b'⟩ := progress ho q c
      rcases List.mem_cons.mp b with rfl|m
      · exact ⟨_,_,Nat.le_refl _,(advance ho a f b').1,c,q⟩
      obtain ⟨u,z,i,j⟩ := ih a b' m
      exact ⟨u,z,Nat.le_trans l i,j⟩

def Occ (o h : Nat) (A : Tab) (x : Nat) := ∃ n y, Fuel o n ∧ Bound o n A ∧ x ≤ n ∧ y ≤ Schedule.V o ∧ RunG o h A n y

def anchor (o : Nat) : Row := .mk (o-1) [] id

def OK (o h : Nat) (A : Tab) (x : Nat) := Occ o h A x ∧ anchor o ∈ A

theorem Occ.small (a : Occ o h A x) (ho : 2 ≤ o) : x ≤ Schedule.V o := by
  obtain ⟨_,_,f,_,l,d,v⟩ := a
  exact Nat.le_trans l (Nat.le_trans (progress ho v f).1 d)

theorem Occ.save (a : Occ o (h+1) A x) (ho : 2 ≤ o) : Occ o h (put h A) (2^x) := by
  obtain ⟨n,y,f,b,l,d,v⟩ := a
  cases v with
  | next u w =>
    have t := f.two ho
    obtain ⟨le,g⟩ := advance ho u f (f.raise ho (by omega))
    have p := Nat.le_trans (pow_ge t (by omega : 1 ≤ n)) le
    have q := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) l) (Nat.pow_le_pow_left t n)
    exact ⟨_,_,g,(b.relax p).grow h,Nat.le_trans q le,d,w⟩

theorem Occ.down (a : Occ o h A x) (ho : 2 ≤ o) (l : k ≤ h) :
    ∃ B, Occ o k B x ∧ Copy o A B id := by
  induction l generalizing A with
  | refl => exact ⟨A,a,Copy.refl _ _⟩
  | @step h l ih =>
    have q : Occ o h (put h A) x := by
      obtain ⟨n,y,f,b,l,d,v⟩ := a.save ho
      exact ⟨_,_,f,b,Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) l,d,v⟩
    obtain ⟨B,z,c⟩ := ih q
    exact ⟨B,z,c.comp (Copy.left _ _ _)⟩

theorem Occ.jump (a : Occ o (i+1) A x) (ho : 2 ≤ o) (l : i < o) (b : t ∈ A)
    (p : t.f (birth o i) = birth o i) : ∃ n, Move o n A t i ∧
      Occ o t.k (glue t.src A (rename o n t (birth o i))) x := by
  obtain ⟨n,y,f,bnd,le,d,v⟩ := a
  cases v with
  | next u w =>
    have t2 := f.two ho
    have g := f.raise ho (by omega : 1 ≤ n)
    obtain ⟨m,z,q,lt,r,h⟩ := pick ho u f g b p
    have l1 := (progress ho w (advance ho u f g).2).1
    refine ⟨n,⟨ho,f,bnd,b,l⟩,m,z,r,?_,Nat.le_trans le (Nat.le_trans (pow_ge t2 (by omega)) q),
      Nat.le_trans lt (Nat.le_trans l1 d),h⟩
    exact (bnd.restore ho f b (Row.mk i [] id)).relax q

/-- Reach height r+1, carrying every old row and keeping the pure labels at r and above.
    If too low, invoke the first saved identity to raise the height before descending. -/
theorem arrange (ho : 2 ≤ o) (a : OK o h A x) (hi : 1 ≤ h) (l : r+2 ≤ o) :
    ∃ B g, Occ o (r+1) B x ∧ Copy o A B g ∧ ∀ j, r ≤ j → j < o → g (birth o j) = birth o j := by
  by_cases c : r < h
  · obtain ⟨B,z,p⟩ := a.1.down ho c
    exact ⟨B,id,z,p,fun _ _ _ => rfl⟩
  cases h with
  | zero => contradiction
  | succ h =>
    obtain ⟨n,m,w⟩ := a.1.jump ho (by omega) a.2 rfl
    have u : r+1 ≤ (anchor o).k := by change r+1 ≤ o-1; omega
    obtain ⟨B,z,p⟩ := w.down ho u
    exact ⟨B,_,z,p.comp m.copy,fun j e f => m.higher (by omega) f⟩

def arena (o : Nat) (ho : 2 ≤ o) : Arena where
  o := o
  ok := OK o
  save := fun a _ => ⟨a.1.save ho,List.mem_append_left _ a.2⟩
  back := by
    intro h k H A P x y f r a b _ hi _ row mp l eq
    obtain ⟨B,g,c,e,fix⟩ := arrange ho a hi l
    have t : Row.mk k P (g ∘ f) ∈ B := e.rows _ row
    have p : (g ∘ f) (birth o r) = birth o r := by rw [Function.comp_apply,eq,fix _ (by omega) (by omega)]
    obtain ⟨n,m,w⟩ := c.jump ho (by omega) t p
    have q := m.copy.comp e
    refine ⟨_,_,⟨w,List.mem_append_left _ b.2⟩,q.map,q.rows,?_,?_⟩
    · intro j e h
      rw [Function.comp_apply,fix j (by omega) h];exact m.higher e h
    · intro j s pos lo
      exact m.undo (e.map.comp mp) pos lo

theorem anchored (ho : 2 ≤ o) : OK o (o-1) [anchor o] 4 := by
  refine ⟨?_,.head _⟩
  have q := (spec ho).2.2
  have f := Fuel.first ho
  have l : 4 ≤ o^o := Nat.le_trans (Nat.pow_le_pow_left ho 2) (Nat.pow_le_pow_right (by omega) ho)
  cases o with
  | zero => contradiction
  | succ k =>
    cases q with
    | next u w =>
      cases u
      exact ⟨_,_,f,(emptyBound ho f).grow k,l,Nat.le_refl _,w⟩

theorem supports (ho : 2 ≤ o) : Supports o (Schedule.V o) :=
  ⟨arena o ho,rfl,anchored ho,fun _ _ _ a => a.1.small ho⟩

theorem starts : 99 ≤ Schedule.chain 1 := by
  obtain ⟨n,y,f,b,l,d,v⟩ := (anchored (o:=2) (by decide)).1
  cases v with
  | next u w =>
    cases w
    obtain ⟨le,_⟩ := advance (by decide) u f (f.raise (by decide) (by omega))
    have a : 256 ≤ n^n := Nat.le_trans (Nat.pow_le_pow_left l 4) (Nat.pow_le_pow_right (by omega) l)
    exact Nat.le_trans (by decide : 99 ≤ 256) (Nat.le_trans a (Nat.le_trans le d))

#print axioms supports
#print axioms starts
end BBZ.DOne.Sched
