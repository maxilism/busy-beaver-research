-- maxilism | CC BY 4.0 for original contributions
import BFamily

/- Exact support at the birth of a point suffices forever. The defining
   equation of a previously emitted set need not be true at later cuts.
   This part does not need a maximal book. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g : Ctx} {i t : Lev} {R N : Rule (cell t)} {M P d K : Nat} {Γ : Hyps g}
variable {B : V g (book (cell t))} {x : V g (pwr (pwr i))} {y : V g (pwr i)} {z : V g (cell t)}

def earlier (v : Le (pwr i) t) (B : V g (book (cell t))) (z : V g (cell t)) (y : V g (pwr i)) :=
  Form.ex (cell t) ((tag v .z (.s y)).conj (lt (.s B) .z (.s z)))

theorem earlierRen (v : Le (pwr i) t) (B : V g (book (cell t))) (z : V g (cell t))
    (y : V g (pwr i)) {h : Ctx} (ρ : Ren g h) :
    (earlier v B z y).ren ρ = earlier v (ρ B) (ρ z) (ρ y) := by
  simp only [earlier,Form.ren,tagRen,ltRen]; rfl

theorem earlierSize (v : Le (pwr i) t) (B : V g (book (cell t))) (z : V g (cell t))
    (y : V g (pwr i)) : sz (earlier v B z y) ≤ 7*typeSlot t+160 := by
  have := tagSize v (.z : V (cell t::g) (cell t)) (.s y)
  have := ltSize (.s B) .z (.s z)
  simp only [earlier,sz,cell,typeSlot] at *; omega

def Safe (R : Rule (cell t)) (K M P d : Nat) :=
  ∀ {g : Ctx} {Γ : Hyps g} {B : V g (book (cell t))} {i : Lev} (u : Le (pwr (pwr i)) t)
    (v : Le (pwr i) t) {x : V g (pwr (pwr i))} {y : V g (pwr i)} {z : V g (cell t)},
    typeSlot (pwr (pwr i)) ≤ K → lin B ∈ Γ → tick R B z ∈ Γ → tag u z x ∈ Γ →
    Form.mem x y ∈ Γ → RPrv M P d Γ (earlier v B z y)

private theorem priorMember {r : V g (cell t)} (w : scale R+500 ≤ M)
    (v : valid R B ∈ Γ) (l : lin B ∈ Γ) (e : lt B r z ∈ Γ) : RPrv M P 20 Γ (member R r) := by
  have b := ptSize B r; have c := ptSize B z
  have f : typeSlot (cell t) ≤ cost R := Nat.le_max_left _ _
  unfold scale at w
  refine RPrv.have' _ (by rw [sz]; omega) ((endsOf l e).mono (by decide)) (.andE (.head _) (.exI B ?_))
  simp only [Form.atV,Form.ren,validRen,ptRen]
  exact .andI (.hyp (by inn)) (.hyp (.head _))

private theorem priorField (w : scale R+500 ≤ M) (v : Le (pwr i) t) (a : valid R B ∈ Γ)
    (l : lin B ∈ Γ) (m : earlier v B z y ∈ Γ) : RPrv M P 24 Γ (field R v y) := by
  refine .exE m (.andE (.head _) (.exHere (.andI (.hyp (.head _)) ?_)))
  have l' := more_mem (cell t) l; have a' := more_mem (cell t) a
  simp only [Form.up,validRen,linRen] at l' a'
  exact priorMember w (.tail _ (.tail _ (.tail _ a'))) (.tail _ (.tail _ (.tail _ l')))
    (.tail _ (.head _))

theorem safeAt (s : Safe R K M P d) (w : scale R+500 ≤ M) (u : Le (pwr (pwr i)) t)
    (v : Le (pwr i) t) (b : typeSlot (pwr (pwr i)) ≤ K) (a : valid R B ∈ Γ)
    (p : pt B z ∈ Γ) (r : tag u z x ∈ Γ) (m : Form.mem x y ∈ Γ) :
    RPrv M P (d+32) Γ (field R v y) := by
  have f : typeSlot (cell t) ≤ cost R := Nat.le_max_left _ _
  unfold scale at w
  refine .andE a (.andE (.tail _ (.head _)) ?_)
  refine RPrv.have' (tick R B z) (Nat.le_trans (tickSize _ _ _) (by omega))
    ((tickOf (.head _) (by inn)).mono (by omega)) ?_
  refine RPrv.have' (earlier v B z y) (Nat.le_trans (earlierSize _ _ _ _) (by omega))
    ((s u v b (by inn) (.head _) (by inn) (by inn)).mono (by omega)) ?_
  exact (priorField w v (R:=R) (by inn) (by inn) (.head _)).mono (by omega)

theorem safeField (s : Safe R K M P d) (w : scale R+500 ≤ M) (u : Le (pwr (pwr i)) t)
    (v : Le (pwr i) t) (b : typeSlot (pwr (pwr i)) ≤ K)
    (m : Form.mem x y ∈ Γ) (a : field R u x ∈ Γ) : RPrv M P (d+36) Γ (field R v y) := by
  refine .exE a (.andE (.head _) (.exE (.tail _ (.head _)) (.andE (.head _) ?_)))
  have r := tagUp (book (cell t)) (Γ:=tag u .z (.s x)::member R .z::
    (tag u .z (.s x)).conj (member R .z)::more (cell t) Γ) (.head _)
  have l := more_mem (book (cell t)) (more_mem (cell t) m)
  simp only [Form.up,fieldRen]
  exact safeAt s w u v b (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ r)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ l))))))

theorem downward (s : Safe R K M P d) (w : scale R+500 ≤ M) (big : K ≤ typeSlot t)
    {j : Lev} (X : V g (pwr j)) (Y : V g j) (l : typeSlot (pwr j) < K) :
    RPrv M P (d+36) [.mem X Y,Guard.ok (guards R) X] (High.allowed (Guard.carrier (guards R) j) Y) := by
  cases j with
  | n => exact .arith fun _ _ => True.intro
  | pwr i =>
    let u := toLevel (pwr (pwr i)) t (by omega)
    let v := toLevel (pwr i) t (by simp only [typeSlot] at l ⊢; omega)
    change RPrv _ _ _ _ (Guard.ok (guards R) Y)
    rw [guardedField R u,guardedField R v]
    exact safeField s w u v (by omega) (.head _) (.tail _ (.head _))

#print axioms downward
end FiniteTypes.Birth
