-- maxilism | CC BY 4.0 for original contributions
import Transfer155
import BusyBeaver
import Contest

set_option autoImplicit false
namespace Binary155
open FreeReturn

def symbol (b : Bool) : Fin 2 := if b then 1 else 0
theorem read_symbol (b : Bool) : decide ((symbol b).val = 1) = b := by cases b <;> rfl

def asTable : TM.Physical 155 2 := fun q b =>
  let a := act q.val (decide (b.val = 1))
  (symbol a.1, a.2.1, if t : a.2.2 < 155 then some ⟨a.2.2,t⟩ else none)

theorem bound : ∀ q : Fin 155, ∀ b : Bool, (act q.val b).2.2 ≤ 155 := by decide +kernel

def cfg (c : Phys) (h : c.q < 155) : TM.Instant 155 2 :=
  ⟨⟨c.q,h⟩, c.pos, fun z => symbol (c.tape z)⟩

theorem cmd (c : Phys) (h : c.q < 155) :
    asTable (cfg c h).state ((cfg c h).tape (cfg c h).pos) =
      (symbol (act c.q (c.tape c.pos)).1, (act c.q (c.tape c.pos)).2.1,
       if t : c.step.q < 155 then some ⟨c.step.q,t⟩ else none) := by
  exact congrArg (fun x =>
    let a := act c.q x
    (symbol a.1, a.2.1, if t : a.2.2 < 155 then some (⟨a.2.2,t⟩ : Fin 155) else none))
    (read_symbol (c.tape c.pos))

theorem advance (c : Phys) (h : c.q < 155) (t : c.step.q < 155) :
    (cfg c h).move (symbol (act c.q (c.tape c.pos)).1) (act c.q (c.tape c.pos)).2.1
      ⟨c.step.q,t⟩ = cfg c.step t := by
  simp only [cfg,TM.Instant.move,Phys.step]
  congr 1
  funext i
  by_cases u : i = c.pos <;> simp only [u,ite_true,ite_false]

theorem halts {c : Phys} {n : Nat} (h : c.q < 155) (p : c.HaltsAt n) :
    asTable.StopsAt n (cfg c h) := by
  induction n generalizing c with
  | zero =>
    rw [Phys.HaltsAt] at p
    omega
  | succ n ih =>
    rw [Phys.HaltsAt] at p
    rw [TM.Physical.StopsAt,cmd]
    by_cases l : c.step.q < 155
    · rw [dite_eq_left l]
      simp only [advance c h l]
      exact ih l p.2
    · rw [dite_eq_right l]
      change n = 0
      have b : c.step.q ≤ 155 := bound ⟨c.q,h⟩ (c.tape c.pos)
      cases n with
      | zero => rfl
      | succ n =>
        have u := p.2
        rw [Phys.HaltsAt] at u
        have := u.1
        omega

open Writer155 BBZ.DOne BBZ.DOne.T397 in
theorem witness : ∃ n, chain Rev.V 16 + 1309087 ≤ n ∧ asTable.Halts n := by
  obtain ⟨n,hn,d,r,e⟩ := FreeReturn.run397
  rw [same_word] at r
  have t := transfer 1309085 blank (by decide) (by rw [boot]; decide)
  rw [boot,view_entry,view_blank] at t
  have run : origin.HaltsAt (1309085+n) :=
    Phys.halts_of (by rw [origin_view]; exact t.trans r) e
  have yes : asTable.Halts (1309085+n) :=
    ⟨0,0,rfl,rfl,halts (c:=origin) (by decide) run⟩
  have ar (x y : Nat) (h : x+2 ≤ y) : x+1309087 ≤ 1309085+y := by omega
  exact ⟨_,ar _ _ hn,yes⟩

open BBZ.DOne BBZ.DOne.T397 in
theorem value155 : chain Rev.V 16 + 1309087 ≤ LaverStacks.BB 155 2 := by
  obtain ⟨n,b,p⟩ := witness
  exact Nat.le_trans b ((LaverStacks.bb_spec 155 2).2 asTable n p)

theorem bound155 : Loader.number + 1309088 ≤ LaverStacks.BB 155 2 := by
  have greater := BBZ.DOne.T397.exceeds
  have value := value155
  omega

theorem loader155 : ∃ t, asTable.Halts t ∧
    (∀ n, asTable.Halts n → n = t) ∧
    (∀ (o : Bool) (m : Int), CSource.CReturns o m ↔ m = (Loader.number : Int)) ∧
    Loader.number + 1309088 ≤ t ∧ t ≤ LaverStacks.BB 155 2 := by
  obtain ⟨t,b,h⟩ := witness
  have greater := BBZ.DOne.T397.exceeds
  exact ⟨t,h,fun _ u => u.unique h,CSource.C_number,by omega,(LaverStacks.bb_spec 155 2).2 _ _ h⟩

end Binary155
#print axioms Binary155.witness
#print axioms Binary155.value155
#print axioms Binary155.bound155
#print axioms Binary155.loader155
