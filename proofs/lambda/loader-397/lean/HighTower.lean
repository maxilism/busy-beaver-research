-- maxilism | CC BY 4.0 for original contributions
import HighLift

/- Repeated word formation, starting at the numbers. Each stage cuts in
   the preceding order proof once. Sibling branches share a height bound. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g : Ctx} {M P : Nat} {Γ : Hyps g}

def level : Nat → Lev
  | 0 => n
  | j+1 => word (level j)

def alphabet : (j : Nat) → Form [level j]
  | 0 => numbers
  | j+1 => anyWords (alphabet j)

def comparison : (j : Nat) → Form [level j,level j]
  | 0 => numberOrder
  | j+1 => shortlex (alphabet j) (comparison j)

theorem levelSize (j : Nat) : typeSlot (level j) = 3+3*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [level,typeSlot]; omega

theorem towerScale (j : Nat) : scale (alphabet j) (comparison j) ≤ 121+52*j := by
  induction j with
  | zero => change 121 ≤ 121; decide
  | succ j ih =>
    refine Nat.le_trans (nextScale (alphabet j) (comparison j)) ?_
    omega

theorem towerGood (j : Nat) (lo : high g ≤ 3) (w : 326+52*j ≤ M) :
    RPrv M P (900+404*j) Γ (good (alphabet j) (comparison j)) := by
  induction j with
  | zero =>
    exact RPrv.andI ((baseInhabited (by omega)).mono (by decide))
      (RPrv.andI (baseTrans.mono (by decide))
        (RPrv.andI (baseAnti.mono (by decide)) ((baseWO lo (by omega)).mono (by decide))))
  | succ j ih =>
    let S := alphabet j
    let T := comparison j
    have a : scale S T ≤ 121+52*j := towerScale j
    have b : limit S ≤ scale S T := Nat.le_max_left _ _
    have c := levelSize j
    have u : sz (good (g:=g) S T) ≤ M := Nat.le_trans (goodSize _ _) (by omega)
    refine RPrv.mono (d:=900+404*j+404) ?_ (by omega)
    refine RPrv.have' _ u ((ih (by omega)).mono (by omega)) (useGood (.head _) ?_)
    intro Δ o e
    exact (o.liftWords e lo (by omega)).mono (by omega)

/-- All words over level j are comparable and form a new inhabited
    ordered alphabet. Appending any allowed letter increases length by one. -/
def stageLaw (j : Nat) : Form [] :=
  (appendLaw (alphabet j)).conj
    ((good (alphabet (j+1)) (comparison (j+1))).conj
      (totalOn (alphabet (j+1)) (comparison (j+1))))

theorem stageSize (j : Nat) : sz (stageLaw j) ≤ 326+52*j := by
  have a := towerScale j
  have b := towerScale (j+1)
  have c := levelSize (j+1)
  have f : limit (alphabet j) ≤ scale (alphabet j) (comparison j) := Nat.le_max_left _ _
  have v := goodSize (g:=[]) (alphabet (j+1)) (comparison (j+1))
  have r := appendSize (g:=[]) (alphabet j)
  have h := totalOnSize (alphabet (j+1)) (comparison (j+1))
  unfold scale limit at b v
  simp only [stageLaw,sz]; omega

theorem stageProof (j : Nat) :
    RPrv (326+52*j) 0 (1304+404*j) [] (stageLaw j) := by
  let S := alphabet j
  let T := comparison j
  have a : scale S T ≤ 121+52*j := towerScale j
  have b : limit S ≤ scale S T := Nat.le_max_left _ _
  have c := levelSize j
  have u : sz (good (g:=[]) S T) ≤ 326+52*j := Nat.le_trans (goodSize _ _) (by omega)
  refine RPrv.mono (d:=1298+404*j+6) ?_ (by omega)
  refine RPrv.have' _ u ((towerGood j (by decide) (by omega)).mono (by omega))
    (useGood (.head _) ?_)
  intro Δ o e
  refine RPrv.andI ((o.law (by decide) (by omega)).mono (by unfold cost; omega)) ?_
  refine RPrv.andI ((o.liftWords e (by decide) (by omega)).mono (by omega)) ?_
  exact (o.comparable (by decide) (by omega)).mono (by omega)

theorem towerTree (j : Nat) :
    RTree (1314+208*j) 0 (1304+404*j) [(stageLaw j).neg] := by
  have w : 1314+208*j = wid (326+52*j) := by unfold wid; omega
  rw [w]
  exact stageProof j ⟨by omega, Nat.zero_le _, by simp⟩ (stageSize j)

#print axioms towerTree
end FiniteTypes.Ordered.High
