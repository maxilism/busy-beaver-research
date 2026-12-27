-- maxilism | CC BY 4.0 for original contributions
import HighData
import HighOrder

set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P d : Nat} {Γ : Hyps g}

def functional (S : Form [t]) (p : V g (word t)) (m : VN g) :=
  Form.all n ((ltN .z (.s m)).imp (single (fiber S (.s p) (.s m) .z)))

def graph (S : Form [t]) (p : V g (word t)) (m : VN g) :=
  (complete S p m).conj ((functional S p m).conj (sound S p m))

structure Insert (Γ : Hyps g) (S : Form [t]) (p q : V g (word t)) (m l : VN g) (y : V g t) : Prop where
  old : graph S p m ∈ Γ
  grow : plus p q m y ∈ Γ
  succ : succF m l ∈ Γ
  letter : allowed S y ∈ Γ

theorem graphRen (S : Form [t]) (p : V g (word t)) (m : VN g) (ρ : Ren g h) :
    (graph S p m).ren ρ = graph S (ρ p) (ρ m) := by
  simp only [graph,functional,Form.ren,completeRen,soundRen,allRen,impRen,singleRen,fiberRen,ltN]
  rfl

theorem graphSize (S : Form [t]) (p : V g (word t)) (m : VN g) :
    sz (graph S p m) ≤ limit S + 27 := by
  have a := fiberSize S (.s p : V (n::g) (word t)) (.s m) .z
  have b := singleSize (fiber S (.s p : V (n::g) (word t)) (.s m) .z)
  have c := locatedSize S (.z : V (cell t::g) (cell t)) (.s m)
  have u : 7*typeSlot t + 100 ≤ limit S := Nat.le_max_right _ _
  simp only [graph,complete,functional,sound,ltN,sz,sz_all,sz_imp,cell,typeSlot]
  omega

variable {S : Form [t]} {p q : V g (word t)} {m l i : VN g} {y : V g t} {z : V g (cell t)}

theorem graphUp (k : Lev) (a : graph S p m ∈ Γ) : graph S (.s p) (.s m) ∈ more k Γ := by
  have b := more_mem k a
  unfold Form.up at b
  rwa [graphRen] at b

theorem allowedUp (k : Lev) (a : allowed S y ∈ Γ) : allowed S (.s y) ∈ more k Γ := by
  have b := more_mem k a
  unfold Form.up at b
  rwa [allowedRen] at b

theorem readUp (k : Lev) (a : readAt S p m i y ∈ Γ) :
    readAt S (.s p) (.s m) (.s i) (.s y) ∈ more k Γ := by
  have b := more_mem k a
  unfold Form.up at b
  rwa [readRen] at b

theorem plusUp (k : Lev) (a : plus p q m y ∈ Γ) :
    plus (.s p) (.s q) (.s m) (.s y) ∈ more k Γ := by
  have b := more_mem k a
  unfold Form.up at b
  rwa [plusRen] at b

theorem Insert.up (a : Insert Γ S p q m l y) (k : Lev) :
    Insert (more k Γ) S (.s p) (.s q) (.s m) (.s l) (.s y) :=
  ⟨graphUp k a.old,plusUp k a.grow,more_mem k a.succ,allowedUp k a.letter⟩

theorem Insert.add (a : Insert Γ S p q m l y) (f : Form g) :
    Insert (f::Γ) S p q m l y :=
  ⟨.tail _ a.old,.tail _ a.grow,.tail _ a.succ,.tail _ a.letter⟩

theorem plusAt (p : V g (word t)) (z : V g (cell t)) (m : VN g) (y : V g t) :
    ((Form.mem (.s p) .z).or (code .z (.s m) (.s y))).atV z =
    (Form.mem p z).or (code z m y) := by
  simp only [Form.or,Form.atV,Form.ren,codeRen]; rfl

theorem plusGet (e : plus p q m y ∈ Γ) (h : Form.mem q z ∈ Γ) :
    RPrv M P 4 Γ ((Form.mem p z).or (code z m y)) := by
  rw [← plusAt]
  exact RPrv.setE e z (.hyp h)

theorem plusPut (e : plus p q m y ∈ Γ)
    (h : RPrv M P d Γ ((Form.mem p z).or (code z m y))) :
    RPrv M P (d+4) Γ (.mem q z) :=
  RPrv.setI (a:=(Form.mem (.s p) .z).or (code .z (.s m) (.s y))) e z (by rwa [plusAt])

theorem completeAt (a : graph S p m ∈ Γ) (i : VN g) :
    RPrv M P 2 Γ (.ex t (fiber S p m i)) := by
  unfold graph complete at a
  refine RPrv.andE a ?_
  have e : (Form.ex t (fiber S (.s p) (.s m) .z)).atV i = Form.ex t (fiber S p m i) := by
    simp only [Form.atV,Form.ren,fiberRen]; rfl
  rw [← e]
  exact RPrv.all (.head _) i

theorem singlePos (a : graph S p m ∈ Γ) (b : ltN i m ∈ Γ) :
    RPrv M P 5 Γ (single (fiber S p m i)) := by
  unfold graph functional at a
  refine RPrv.andE a (RPrv.andE (.tail _ (.head _)) ?_)
  refine RPrv.allE (.head _) i ?_
  simp only [Form.atV,impRen,singleRen,fiberRen]
  exact RPrv.mp (a:=ltN i m) (.head _) (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b))))))

theorem locate (a : graph S p m ∈ Γ) (b : Form.mem p z ∈ Γ) :
    RPrv M P 5 Γ (located S z m) := by
  unfold graph sound at a
  refine RPrv.andE a (RPrv.andE (.tail _ (.head _)) ?_)
  refine RPrv.allE (.tail _ (.head _)) z ?_
  simp only [Form.atV,impRen,locatedRen]
  exact RPrv.mp (a:=Form.mem p z) (.head _) (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b))))))

#print axioms singlePos
end FiniteTypes.Ordered.High
