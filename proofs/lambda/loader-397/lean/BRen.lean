-- maxilism | CC BY 4.0 for original contributions
import BData

/- Renaming for closed rules and their order predicates. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h : Ctx} {k : Lev}

theorem seeRen (B : V g (book k)) (x y : V g k) (ρ : Ren g h) :
    (see B x y).ren ρ = see (ρ B) (ρ x) (ρ y) := by
  simp only [see,Form.ren,Pair_ren] <;> rfl

theorem ptRen (B : V g (book k)) (x : V g k) (ρ : Ren g h) :
    (pt B x).ren ρ = pt (ρ B) (ρ x) := by
  simp only [pt,seeRen] <;> rfl

theorem ltRen (B : V g (book k)) (x y : V g k) (ρ : Ren g h) :
    (lt B x y).ren ρ = lt (ρ B) (ρ x) (ρ y) := by
  simp only [lt,Form.ren,Eqv_ren,seeRen] <;> rfl

theorem tickRen (R : Rule k) (B : V g (book k)) (x : V g k) (ρ : Ren g h) :
    (tick R B x).ren ρ = tick R (ρ B) (ρ x) := by
  unfold tick
  rw [ren_ren]; apply ren_ext
  intro j v; cases v with
  | z => rfl
  | s v => cases v with
    | z => rfl
    | s v => nomatch v

theorem endsRen (B : V g (book k)) (ρ : Ren g h) :
    (ends B).ren ρ = ends (ρ B) := by
  simp only [ends,allRen,impRen,Form.ren,ptRen,ltRen] <;> rfl

theorem chainRen (B : V g (book k)) (ρ : Ren g h) :
    (chain B).ren ρ = chain (ρ B) := by
  simp only [chain,allRen,impRen,ltRen] <;> rfl

theorem triRen (B : V g (book k)) (x y : V g k) (ρ : Ren g h) :
    (tri B x y).ren ρ = tri (ρ B) (ρ x) (ρ y) := by
  simp only [tri,Form.or,Form.ren,Eqv_ren,ltRen] <;> rfl

theorem totalRen (B : V g (book k)) (ρ : Ren g h) :
    (total B).ren ρ = total (ρ B) := by
  simp only [total,allRen,impRen,ptRen,triRen] <;> rfl

theorem linRen (B : V g (book k)) (ρ : Ren g h) :
    (lin B).ren ρ = lin (ρ B) := by
  simp only [lin,Form.ren,endsRen,chainRen,totalRen] <;> rfl

theorem obeyRen (R : Rule k) (B : V g (book k)) (ρ : Ren g h) :
    (obey R B).ren ρ = obey R (ρ B) := by
  simp only [obey,allRen,impRen,ptRen,tickRen] <;> rfl

theorem colsRen (B U : V g (book k)) (x y : V g k) (ρ : Ren g h) :
    (cols B U x y).ren ρ = cols (ρ B) (ρ U) (ρ x) (ρ y) := by
  simp only [cols,allRen,impRen,Form.iffF,Form.ren,ltRen] <;> rfl

theorem agreeRen (B U : V g (book k)) (x : V g k) (ρ : Ren g h) :
    (agree B U x).ren ρ = agree (ρ B) (ρ U) (ρ x) := by
  simp only [agree,Form.ren,ptRen,colsRen] <;> rfl

theorem pastRen (B U : V g (book k)) (x : V g k) (ρ : Ren g h) :
    (past B U x).ren ρ = past (ρ B) (ρ U) (ρ x) := by
  simp only [past,allRen,impRen,ltRen,agreeRen] <;> rfl

theorem samePastRen (B U : V g (book k)) (x y : V g k) (ρ : Ren g h) :
    (samePast B U x y).ren ρ = samePast (ρ B) (ρ U) (ρ x) (ρ y) := by
  simp only [samePast,Form.ren,colsRen,pastRen] <;> rfl

theorem initialRen (B U : V g (book k)) (ρ : Ren g h) :
    (initial B U).ren ρ = initial (ρ B) (ρ U) := by
  simp only [initial,allRen,impRen,ptRen,agreeRen] <;> rfl

theorem badRen (B U : V g (book k)) (x : V g k) (ρ : Ren g h) :
    (bad B U x).ren ρ = bad (ρ B) (ρ U) (ρ x) := by
  simp only [bad,Form.ren,ptRen,agreeRen] <;> rfl

theorem earlyRen (B U : V g (book k)) (x : V g k) (ρ : Ren g h) :
    (early B U x).ren ρ = early (ρ B) (ρ U) (ρ x) := by
  simp only [early,Form.ren,pastRen,badRen] <;> rfl

theorem compareTestRen (B : V g (book k)) (ρ : Ren g h) :
    (compareTest B).ren ρ = compareTest (ρ B) := by
  simp only [compareTest,allRen,impRen,Form.ren,badRen,earlyRen] <;> rfl

theorem hitRen (B : V g (book k)) (S : V g (pwr k)) (x : V g k) (ρ : Ren g h) :
    (hit B S x).ren ρ = hit (ρ B) (ρ S) (ρ x) := by
  simp only [hit,Form.ren,ptRen] <;> rfl

theorem firstRen (B : V g (book k)) (S : V g (pwr k)) (x : V g k) (ρ : Ren g h) :
    (first B S x).ren ρ = first (ρ B) (ρ S) (ρ x) := by
  simp only [first,allRen,impRen,Form.ren,ltRen,hitRen] <;> rfl

theorem minTestRen (B : V g (book k)) (ρ : Ren g h) :
    (minTest B).ren ρ = minTest (ρ B) := by
  simp only [minTest,allRen,impRen,Form.ren,hitRen,firstRen] <;> rfl

theorem validRen (R : Rule k) (B : V g (book k)) (ρ : Ren g h) :
    (valid R B).ren ρ = valid R (ρ B) := by
  simp only [valid,Form.ren,linRen,obeyRen,compareTestRen,minTestRen] <;> rfl

theorem memberRen (R : Rule k) (x : V g k) (ρ : Ren g h) :
    (member R x).ren ρ = member R (ρ x) := by
  simp only [member,Form.ren,ptRen,validRen] <;> rfl

theorem edgeRen (R : Rule k) (x y : V g k) (ρ : Ren g h) :
    (edge R x y).ren ρ = edge R (ρ x) (ρ y) := by
  simp only [edge,Form.ren,ltRen,validRen] <;> rfl

theorem joinedRen (R : Rule k) (U : V g (book k)) (ρ : Ren g h) :
    (joined R U).ren ρ = joined R (ρ U) := by
  simp only [joined,allRen,impRen,Form.iffF,Form.ren,ptRen,ltRen,memberRen,edgeRen] <;> rfl

theorem extraRen (R : Rule k) (c x : V g k) (ρ : Ren g h) :
    (extra R c x).ren ρ = extra R (ρ c) (ρ x) := by
  simp only [extra,Form.or,Form.ren,Eqv_ren,memberRen] <;> rfl

theorem extraLtRen (R : Rule k) (c x y : V g k) (ρ : Ren g h) :
    (extraLt R c x y).ren ρ = extraLt R (ρ c) (ρ x) (ρ y) := by
  simp only [extraLt,Form.or,Form.ren,Eqv_ren,memberRen,edgeRen] <;> rfl

theorem addedRen (R : Rule k) (c : V g k) (U : V g (book k)) (ρ : Ren g h) :
    (added R c U).ren ρ = added R (ρ c) (ρ U) := by
  simp only [added,allRen,impRen,Form.iffF,Form.ren,ptRen,ltRen,extraRen,extraLtRen] <;> rfl

theorem topPtRen (B : V g (book k)) (c x : V g k) (ρ : Ren g h) :
    (topPt B c x).ren ρ = topPt (ρ B) (ρ c) (ρ x) := by
  simp only [topPt,Form.or,Form.ren,Eqv_ren,ptRen] <;> rfl

theorem topLtRen (B : V g (book k)) (c x y : V g k) (ρ : Ren g h) :
    (topLt B c x y).ren ρ = topLt (ρ B) (ρ c) (ρ x) (ρ y) := by
  simp only [topLt,Form.or,Form.ren,Eqv_ren,ptRen,ltRen] <;> rfl

theorem extendRen (B U : V g (book k)) (c : V g k) (ρ : Ren g h) :
    (extend B U c).ren ρ = extend (ρ B) (ρ U) (ρ c) := by
  simp only [extend,allRen,impRen,Form.iffF,Form.ren,ptRen,ltRen,topPtRen,topLtRen] <;> rfl

theorem fullPastRen (B U : V g (book k)) (c : V g k) (ρ : Ren g h) :
    (fullPast B U c).ren ρ = fullPast (ρ B) (ρ U) (ρ c) := by
  simp only [fullPast,allRen,impRen,Form.iffF,Form.ren,ptRen,ltRen,initialRen] <;> rfl

end FiniteTypes.Birth
