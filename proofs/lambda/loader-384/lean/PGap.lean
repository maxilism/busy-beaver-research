-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction by hzyhhzy.
import PTransfer
set_option autoImplicit false
namespace BBZ.DOne.Port384
open Udigit (tm Later tm_lt tm_zero tm_two)
open Phys
variable {o K a b x n z : Nat}

section
variable [Ladder] {k h y m H L : Nat} {T A : Tab}
theorem run_later (r : RunG o h T n y) : Later o 0 n → Later o 0 y := by
  induction r using RunG.rec
    (motive_2 := fun _ _ n _ m y _ => Later o 0 n → Later o 0 m → Later o 0 y) with
  | zero => intro p; exact p.pow ⟨0,Udigit.From.refl _,tm_zero.symm⟩
  | next _ _ ih ig => intro p; exact ig (ih p p)
  | done => assumption
  | reject _ _ ih => rename_i p q; exact ih p (q.pow p)
  | invoke _ _ _ _ _ ih ig => rename_i p q; exact ig p (ih q)

theorem sweep_later (r : SweepG o k T n A m y) (p : Later o 0 n) (q : Later o 0 m) : Later o 0 y := by
  induction A generalizing m with
  | nil => cases r; exact q
  | cons t A ih => cases r with
    | reject _ r => exact ih r (q.pow p)
    | invoke _ _ _ g r => exact ih r (run_later g q)
inductive Reach (o H : Nat) (U : Tab) (N : Nat) : Nat → Tab → Nat → Prop where
  | root : Reach o H U N H U N
  | next {k n m : Nat} {T : Tab} : Reach o H U N (k+1) T n → SweepG o k T n T n m → Reach o H U N k (put k T) m
  | invoke {k n m : Nat} {T A B : Tab} {t : Row} : Reach o H U N (k+1) T n → T = A ++ t::B → SweepG o k T n A n m →
      t.f (lab o (lev o t.k)) = lab o (lev o t.k) → Laws o n t → Reach o H U N t.k (ret o n T t) m
end

def Time (o x : Nat) : Prop := ∃ i, x = tm o i
theorem nam_nil [Ladder] {x j : Nat} (e : Nam o [] x j) : False := by
  cases e with
  | tag m => cases m
  | image m _ => cases m
end BBZ.DOne.Port384
