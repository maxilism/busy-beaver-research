-- maxilism | CC BY 4.0 for original contributions
import BDown

/- A generative rule need only find *some* fresh output when a template
   is missing an existing exact set. It need not emit that particular
   output. Maximality then forbids the failure. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Guard
variable {g h : Ctx} {k t : Lev} {R N : Rule (cell t)} {M P d K H : Nat} {Γ : Hyps g}

def fresh (N : Rule k) (B : V g (book k)) :=
  Form.ex k ((tick N (.s B) .z).conj (pt (.s B) .z).neg)

theorem freshRen (N : Rule k) (B : V g (book k)) (ρ : Ren g h) :
    (fresh N B).ren ρ = fresh N (ρ B) := by
  simp only [fresh,Form.ren,tickRen,ptRen]; rfl

theorem freshSize (N : Rule k) (B : V g (book k)) : sz (fresh N B) ≤ cost N+154 := by
  have a := tickSize N (.s B) .z; have b := ptSize (.s B) .z
  simp only [fresh,sz,cost] at *; omega

theorem noMore {L : Rule k} {B : V g (book k)} (i : closed L B ∈ Γ) (j : fresh L B ∈ Γ)
    {a : Form g} : RPrv M P 7 Γ a := by
  refine .exE j (.andE (.head _) (.negE (.tail _ (.head _)) ?_))
  have u := more_mem k i
  rw [Form.up,closedRen] at u
  refine .allE (.tail _ (.tail _ (.tail _ u))) .z ?_
  simp only [Form.atV,impRen,ptRen,tickRen]
  exact .mp (.head _) (.hyp (.tail _ (.head _)))

def exactHyps (R : Rule (cell t)) (a : Template K H) :=
  setDef (supported (guards R) a.body) :: more (pwr a.el) (env (guards R) a.ctx)

/-- The single extra book variable does not occur in the supported
    definition. Its sole purpose is to expose the actual maximal order. -/
def Progress (R N : Rule (cell t)) (M P d : Nat) (a : Template K H) :=
  ∀ {Δ : Hyps (book (cell t)::pwr a.el::a.ctx)},
    (∀ b ∈ exactHyps R a, b.up (book (cell t)) ∈ Δ) →
    joined R .z ∈ Δ → valid R .z ∈ Δ → (Guard.ok (guards R) (.s .z)).neg ∈ Δ →
    RPrv M P d Δ (fresh N .z)

theorem admitFromProgress (f : Laws R N M P d) (w : weight R N+500 ≤ M)
    (a : Template K H) (p : Progress R N M P d a) :
    Admits (guards R) M P (measure R N d) a := by
  unfold Admits
  have z := guardsSize R a.el
  have q : max (scale R) (cost N)+500 ≤ M := w
  refine RPrv.mono (withSolution f w (e:=d+10) ?_) (by unfold measure weight scale; omega)
  intro Δ h j v c
  rw [Form.up,okRen]
  refine .contra ?_ (by rw [okSize]; omega)
  refine RPrv.have' (fresh N .z) (Nat.le_trans (freshSize _ _) (by omega))
    ((p (fun b m => .tail _ (h b m)) (.tail _ j) (.tail _ v) (.head _)).mono (by omega)) ?_
  exact (noMore (.tail _ (.tail _ c)) (.head _)).mono (by omega)

/-- Only rule-specific proof obligations. All the order construction,
    well-order tests, and final least-failure comprehension are separate. -/
structure Generator (R N : Rule (cell t)) (K H M P d : Nat) (L : List (Template K H)) : Prop where
  big : K ≤ typeSlot t
  space : weight R N + 8*K + 34*H + 1000 ≤ M
  laws : Laws R N M P d
  seed : Seeded R N K M P d
  safe : Safe R K M P d
  progresses : ∀ a ∈ L, Progress R N M P d a

#print axioms admitFromProgress
end FiniteTypes.Birth
