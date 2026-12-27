-- maxilism | CC BY 4.0 for original contributions
import GData
import HighCollect

/-! Collect with guarded, well-ordered set parameters interleaved with
    numbers. Move the numeric variables to the low tail of High.Args
    and minimize only on the positive variables. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free Ordered.High
variable {g h : Ctx} {A : Domain} {Γ : Hyps g} {W M P m : Nat} {k : Lev}

/-- Number of actual ordered positions in a source context. -/
def positives : Ctx → Nat
  | [] => 0
  | n :: g => positives g
  | pwr _ :: g => positives g + 1

theorem positives_le (g : Ctx) : positives g ≤ g.length := by
  induction g with
  | nil => exact Nat.le_refl _
  | cons i g ih => cases i <;> simp only [positives,List.length_cons] <;> omega

/-- Slide a new number past all ordered slots, into the low context.
    The two renamings encode the new variable and decode every old slot
    with the original meaning. -/
private theorem insertNumber {ρ : Ren h g} (p : Ordered.High.Args Γ k W (@ρ) m) (x : VN g) :
    ∃ (j : Ctx) (f : Ren (n::h) j) (r : Ren j g), Ordered.High.Args Γ k W r m ∧
      ∀ {i} (v : V (n::h) i), r (f v) = put ρ x v := by
  induction p with
  | low ρ l =>
    refine ⟨_, (fun v => v), put ρ x, .low _ ?_, fun _ => rfl⟩
    exact Nat.max_le.mpr ⟨typeSlot_pos k, l⟩
  | @arg h i m ρ S T y _ o a b ih =>
    obtain ⟨j,f,r,p,t⟩ := ih
    let τ : Ren (n::pwr i::h) (pwr i::j) :=
      put (lift (pwr i) (thenR (wk n) f)) (.s (f .z))
    refine ⟨_, τ, put r y, .arg p o a b, ?_⟩
    intro _ v
    cases v with
    | z => exact t .z
    | s v => cases v with
      | z => rfl
      | s v => exact t (.s v)

/-- Factor any assignment through the ordered-first context. For the
    identity assignment the maps give an injection and a left inverse. -/
theorem factorArgs (k : Lev) (c : Covers A Γ)
    (o : ∀ {i : Lev} (_x : V g (pwr i)), ∃ T : Form [pwr i,pwr i],
      OrderedOn Γ (A i) T ∧ scale (A i) T ≤ W) (ρ : Ren h g) :
    ∃ (j : Ctx) (f : Ren h j) (r : Ren j g), Ordered.High.Args Γ k W r (positives h) ∧
      ∀ {i} (v : V h i), r (f v) = ρ v := by
  induction h with
  | nil => exact ⟨[], (fun v => v), ρ, .low _ (Nat.zero_le _), fun _ => rfl⟩
  | cons i h ih =>
    obtain ⟨j,f,r,p,t⟩ := ih (fun v => ρ (.s v))
    cases i with
    | n =>
      obtain ⟨l,α,β,q,u⟩ := insertNumber p (ρ .z)
      refine ⟨l, thenR (lift n f) α, β, q, ?_⟩
      intro _ v
      cases v with
      | z => exact u .z
      | s v => exact (u (.s (f v))).trans (t v)
    | pwr i =>
      obtain ⟨T,hT,b⟩ := o (ρ .z)
      refine ⟨_, lift (pwr i) f, put r (ρ .z), .arg p hT (c _) b, ?_⟩
      intro _ v
      cases v with
      | z => rfl
      | s v => exact t v

/-- The sharp version depends on the number of positive source parameters
    and the length of the ambient context separately. -/
theorem fromOrdersAt (c : Covers A Γ)
    (o : ∀ {i : Lev} (_x : V g (pwr i)), ∃ T : Form [pwr i,pwr i],
      OrderedOn Γ (A i) T ∧ scale (A i) T ≤ W) (ρ : Ren h g)
    (a : Form (k::h)) (u : typeSlot k ≤ W) (v : high g ≤ W) (z : sz a ≤ W)
    (m : W+80+16*g.length+18*positives h ≤ M) :
    RPrv M P (2*W+100+6*g.length+40*positives h) Γ (Ordered.hasSet (a.ren (lift k ρ))) := by
  obtain ⟨j,f,r,p,t⟩ := factorArgs k c o ρ
  have e : (a.ren (lift k f)).ren (lift k r) = a.ren (lift k ρ) := by
    refine Form.comp _ _ _ _ ?_
    intro _ x
    cases x with
    | z => rfl
    | s x => exact congrArg V.s (t x)
  rw [← e]
  exact p.collect _ (Nat.le_refl _) u v (by rwa [sz_ren]) m

theorem fromOrders (c : Covers A Γ)
    (o : ∀ {i : Lev} (_x : V g (pwr i)), ∃ T : Form [pwr i,pwr i],
      OrderedOn Γ (A i) T ∧ scale (A i) T ≤ W)
    (a : Form (k::g)) (u : typeSlot k ≤ W) (v : high g ≤ W) (z : sz a ≤ W)
    (m : W+80+34*g.length ≤ M) :
    RPrv M P (2*W+100+46*g.length) Γ (Ordered.hasSet a) := by
  have := positives_le g
  have q := fromOrdersAt (P:=P) (M:=M) c o (fun v => v) a u v z (by omega)
  rw [Form.ident _ _ (by intro _ y; cases y <;> rfl)] at q
  exact q.mono (by omega)

#print axioms fromOrders
end FiniteTypes.Guard
