-- maxilism | CC BY 4.0 for original contributions
import BPull
import BFinish
import GClosure

/- The domains are closed even if the book witnessing maximality was
   introduced in an arbitrary surrounding context. The guard names the
   union via `member`, never the variable for that book. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
open Ordered.High (raiseSlot allowed inhabited)
variable {g h : Ctx} {j t : Lev} {R N : Rule (cell t)} {M P d e K H : Nat} {Γ : Hyps g}

theorem slotEq (x : typeSlot j = typeSlot t) : j = t := by
  induction j generalizing t with
  | n => cases t with
    | n => rfl
    | pwr i => have := typeSlot_pos i; simp only [typeSlot] at x; omega
  | pwr j ih => cases t with
    | n => have := typeSlot_pos j; simp only [typeSlot] at x; omega
    | pwr t => simp only [typeSlot] at x; exact congrArg pwr (ih (by omega))

def toLevel (j : Lev) : (t : Lev) → typeSlot j ≤ typeSlot t → Le j t
  | n, h => (slotEq (Nat.le_antisymm h (typeSlot_pos j))).symm ▸ Le.refl j
  | pwr i, h => if a : typeSlot j ≤ typeSlot i then .up (toLevel j i a)
    else by
      have b : j = pwr i := slotEq (by simp only [typeSlot] at h ⊢; omega)
      subst j; exact .refl _

theorem levelEq (u v : Le j t) : u = v := by
  induction u with
  | refl =>
    cases v with
    | refl => rfl
    | up v => have := raiseSlot v; simp only [typeSlot] at this; omega
  | up u ih =>
    cases v with
    | refl => have := raiseSlot u; simp only [typeSlot] at this; omega
    | up v => exact congrArg Le.up (ih v)

def guards (R : Rule (cell t)) : Guard.Domain := fun i =>
  if z : typeSlot (pwr i) ≤ typeSlot t then domain R (toLevel _ _ z) else .ar fun _ => True

theorem guardsAt {i : Lev} (R : Rule (cell t)) (u : Le (pwr i) t) :
    guards R i = domain R u := by
  unfold guards; rw [dite_eq_left (raiseSlot u),levelEq (toLevel _ _ (raiseSlot u)) u]

theorem guardsSize (R : Rule (cell t)) (i : Lev) : sz (guards R i) ≤ scale R := by
  unfold guards; split
  · exact fieldSize R _ _
  · exact Nat.zero_le _

theorem guardedField {i : Lev} (R : Rule (cell t)) (u : Le (pwr i) t) (x : V g (pwr i)) :
    Guard.ok (guards R) x = field R u x := by rw [Guard.ok,guardsAt R u,domainAt]

def weight (R N : Rule (cell t)) := max (scale R) (cost N)

def measure (R N : Rule (cell t)) (d : Nat) := d+200*weight R N+20000

theorem withSolution (f : Laws R N M P d) (w : weight R N+500 ≤ M) {a : Form g}
    (p : ∀ {Δ : Hyps (book (cell t)::g)}, (∀ b ∈ Γ, b.up (book (cell t)) ∈ Δ) →
      joined R .z ∈ Δ → valid R .z ∈ Δ → closed N .z ∈ Δ →
      RPrv M P e Δ (a.up (book (cell t)))) :
    RPrv M P (max (d+80*cost R+12020) e + 4) Γ a := by
  have l : max (cost R) (cost N) + 500 ≤ M := by unfold weight scale at w; omega
  refine RPrv.have' (solved R N) (Nat.le_trans (solvedSize _ _) (by omega))
    ((maximal f (by omega)).mono (by omega)) (.exE (.head _) (.andE (.head _) (.andE (.tail _ (.head _)) ?_)))
  refine (p ?_ (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.head _))).mono (by omega)
  intro b m
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (more_mem _ m))))))

/-- A rule implementation may use the order and closedness of the
    union to show that no sort below the cutoff stays empty. -/
def Seeded (R N : Rule (cell t)) (K M P d : Nat) :=
  ∀ {g : Ctx} {Δ : Hyps g} {B : V g (book (cell t))} {i : Lev} (u : Le (pwr i) t),
    typeSlot (pwr i) ≤ K → joined R B ∈ Δ → valid R B ∈ Δ → closed N B ∈ Δ →
    RPrv M P d Δ (inhabited (domain R u))

theorem inhabit (f : Laws R N M P d) (w : weight R N+500 ≤ M) (s : Seeded R N K M P d)
    {i : Lev} (u : Le (pwr i) t) (z : typeSlot (pwr i) ≤ K) :
    RPrv M P (measure R N d) Γ (inhabited (domain R u)) := by
  refine RPrv.mono (withSolution f w (e:=d) ?_) (by unfold measure weight scale; omega)
  intro Δ _ j v c
  rw [Form.up,High.inhabitedRen]
  exact s u z j v c

#print axioms guardsAt
#print axioms inhabit
end FiniteTypes.Birth
