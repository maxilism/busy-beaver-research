-- maxilism | CC BY 4.0 for original contributions
import BRen

/- Uniform size bounds. Each definition adds a small constant to the
   largest of the base slot and the syntax of the local rule. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
variable {g h : Ctx} {k : Lev}

private def quote (k : Lev) := sz (Eqv (.z : V [k] k) .z)
private theorem quoteSize (k : Lev) : quote k ≤ typeSlot k+6 := sz_Eqv _ _
private theorem eqExact (x y : V g k) : sz (Eqv x y) = quote k := by
  cases k with
  | n => rfl
  | pwr i => simp only [quote,Eqv,sz_same]

private def cellCost (k : Lev) := max (typeSlot k+2)
  (max (max (typeSlot k+1) (max (typeSlot k) (quote k+3)+7+3)+7) (typeSlot k+2)+1)+1
private theorem cellSize (k : Lev) : cellCost k ≤ typeSlot k+28 := by
  have := quoteSize k
  unfold cellCost; omega

private theorem seeExact (B : V g (book k)) (x y : V g k) : sz (see B x y) = cellCost k := by
  simp only [see,Pair,Db,sz_IsSet,sz_or,eqExact,sz,cell,typeSlot,cellCost]; omega

theorem seeSize (B : V g (book k)) (x y : V g k) : sz (see B x y) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [seeExact]
  omega

theorem ptSize (B : V g (book k)) (x : V g k) : sz (pt B x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,seeExact]
  omega

theorem ltSize (B : V g (book k)) (x y : V g k) : sz (lt B x y) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [lt,sz,seeExact,eqExact]
  omega

theorem tickSize (R : Rule k) (B : V g (book k)) (x : V g k) : sz (tick R B x) ≤ cost R + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [tick,cost,sz_ren,book,cell]
  omega

theorem endsSize (B : V g (book k)) : sz (ends B) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,ends,sz_all,sz_imp,sz,book,cell,seeExact,eqExact]
  omega

theorem chainSize (B : V g (book k)) : sz (chain B) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [lt,chain,sz_all,sz_imp,sz,book,cell,seeExact,eqExact]
  omega

theorem triSize (B : V g (book k)) (x y : V g k) : sz (tri B x y) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [lt,tri,sz_or,sz,seeExact,eqExact]
  omega

theorem totalSize (B : V g (book k)) : sz (total B) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,tri,total,sz_all,sz_imp,sz_or,sz,book,cell,seeExact,eqExact]
  omega

private theorem linTight (B : V g (book k)) : sz (lin B) ≤ typeSlot k + 90 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,ends,chain,tri,total,lin,sz_all,sz_imp,sz_or,sz,book,cell,seeExact,eqExact]
  omega

theorem linSize (B : V g (book k)) : sz (lin B) ≤ typeSlot k + 150 := by
  exact Nat.le_trans (linTight B) (by omega)

private theorem obeyTight (R : Rule k) (B : V g (book k)) : sz (obey R B) ≤ cost R + 90 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,tick,obey,cost,sz_all,sz_imp,sz_ren,book,cell,seeExact]
  omega

theorem obeySize (R : Rule k) (B : V g (book k)) : sz (obey R B) ≤ cost R + 150 := by
  exact Nat.le_trans (obeyTight R B) (by omega)

theorem colsSize (B U : V g (book k)) (x y : V g k) : sz (cols B U x y) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [lt,cols,sz_all,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

theorem agreeSize (B U : V g (book k)) (x : V g k) : sz (agree B U x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,sz_all,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

theorem pastSize (B U : V g (book k)) (x : V g k) : sz (past B U x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,past,sz_all,sz_imp,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

theorem samePastSize (B U : V g (book k)) (x y : V g k) : sz (samePast B U x y) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,past,samePast,sz_all,sz_imp,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

theorem initialSize (B U : V g (book k)) : sz (initial B U) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,initial,sz_all,sz_imp,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

theorem badSize (B U : V g (book k)) (x : V g k) : sz (bad B U x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,bad,sz_all,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

theorem earlySize (B U : V g (book k)) (x : V g k) : sz (early B U x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,past,bad,early,sz_all,sz_imp,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

private theorem compareTestTight (B : V g (book k)) : sz (compareTest B) ≤ typeSlot k + 90 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,past,bad,early,compareTest,sz_all,sz_imp,sz_iff,sz,book,cell,typeSlot,seeExact,eqExact]
  omega

theorem compareTestSize (B : V g (book k)) : sz (compareTest B) ≤ typeSlot k + 150 := by
  exact Nat.le_trans (compareTestTight B) (by omega)

theorem hitSize (B : V g (book k)) (S : V g (pwr k)) (x : V g k) : sz (hit B S x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,hit,sz,seeExact]
  omega

theorem firstSize (B : V g (book k)) (S : V g (pwr k)) (x : V g k) : sz (first B S x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,hit,first,sz_all,sz_imp,sz,book,cell,seeExact,eqExact]
  omega

private theorem minTestTight (B : V g (book k)) : sz (minTest B) ≤ typeSlot k + 90 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,hit,first,minTest,sz_all,sz_imp,sz,book,cell,typeSlot,seeExact,eqExact]
  omega

theorem minTestSize (B : V g (book k)) : sz (minTest B) ≤ typeSlot k + 150 := by
  exact Nat.le_trans (minTestTight B) (by omega)

private theorem validTight (R : Rule k) (B : V g (book k)) : sz (valid R B) ≤ cost R + 96 := by
  have := linTight B; have := obeyTight R B; have := compareTestTight B; have := minTestTight B
  simp only [valid,sz,cost] at *; omega

private def weight (R : Rule k) := sz (valid R (.z : V [book k] (book k)))
private theorem validExact (R : Rule k) (B : V g (book k)) : sz (valid R B) = weight R := by
  have e := sz_ren (valid R (.z : V [book k] (book k))) (put Ordered.High.nilR B)
  rw [validRen] at e; exact e

theorem validSize (R : Rule k) (B : V g (book k)) : sz (valid R B) ≤ cost R + 150 := by
  have hw : weight R ≤ cost R + 96 := validTight _ _
  unfold cost at hw
  have := quoteSize k; have := cellSize k
  simp only [validExact,cost,book,cell]
  omega

theorem memberSize (R : Rule k) (x : V g k) : sz (member R x) ≤ cost R + 150 := by
  have hw : weight R ≤ cost R + 96 := validTight _ _
  unfold cost at hw
  have := quoteSize k; have := cellSize k
  simp only [pt,validExact,member,cost,sz,book,cell,typeSlot,seeExact]
  omega

theorem edgeSize (R : Rule k) (x y : V g k) : sz (edge R x y) ≤ cost R + 150 := by
  have hw : weight R ≤ cost R + 96 := validTight _ _
  unfold cost at hw
  have := quoteSize k; have := cellSize k
  simp only [lt,validExact,edge,cost,sz,book,cell,typeSlot,seeExact,eqExact]
  omega

theorem joinedSize (R : Rule k) (U : V g (book k)) : sz (joined R U) ≤ cost R + 150 := by
  have hw : weight R ≤ cost R + 96 := validTight _ _
  unfold cost at hw
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,validExact,member,edge,joined,cost,sz_all,sz_iff,sz,book,cell,typeSlot,seeExact,eqExact]
  omega

theorem extraSize (R : Rule k) (c x : V g k) : sz (extra R c x) ≤ cost R + 150 := by
  have hw : weight R ≤ cost R + 96 := validTight _ _
  unfold cost at hw
  have := quoteSize k; have := cellSize k
  simp only [pt,validExact,member,extra,cost,sz_or,sz,book,cell,typeSlot,seeExact,eqExact]
  omega

theorem extraLtSize (R : Rule k) (c x y : V g k) : sz (extraLt R c x y) ≤ cost R + 150 := by
  have hw : weight R ≤ cost R + 96 := validTight _ _
  unfold cost at hw
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,validExact,member,edge,extraLt,cost,sz_or,sz,book,cell,typeSlot,seeExact,eqExact]
  omega

theorem addedSize (R : Rule k) (c : V g k) (U : V g (book k)) : sz (added R c U) ≤ cost R + 150 := by
  have hw : weight R ≤ cost R + 96 := validTight _ _
  unfold cost at hw
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,validExact,member,edge,extra,extraLt,added,cost,sz_all,sz_iff,sz_or,sz,book,cell,typeSlot,seeExact,eqExact]
  omega

theorem topPtSize (B : V g (book k)) (c x : V g k) : sz (topPt B c x) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,topPt,sz_or,seeExact,eqExact]
  omega

theorem topLtSize (B : V g (book k)) (c x y : V g k) : sz (topLt B c x y) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,topLt,sz_or,sz,seeExact,eqExact]
  omega

theorem extendSize (B U : V g (book k)) (c : V g k) : sz (extend B U c) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,topPt,topLt,extend,sz_all,sz_iff,sz_or,sz,book,cell,seeExact,eqExact]
  omega

theorem fullPastSize (B U : V g (book k)) (c : V g k) : sz (fullPast B U c) ≤ typeSlot k + 150 := by
  have := quoteSize k; have := cellSize k
  simp only [pt,lt,cols,agree,initial,fullPast,sz_all,sz_imp,sz_iff,sz,book,cell,seeExact,eqExact]
  omega

#print axioms fullPastSize
end FiniteTypes.Birth
