-- maxilism | CC BY 4.0 for original contributions
import BRead

/- Appending one last point. The right-to-left half of the edge law
   already excludes an old point equal to the new last point: such
   a pair would have to be both equal and strictly ordered. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
open Ordered.High (eqRefl eqSymm eqTrans)
variable {g : Ctx} {k : Lev} {B U : V g (book k)} {x y z c : V g k}
variable {M P d : Nat} {Γ : Hyps g} {F : Form g}

private structure App (M : Nat) (Γ : Hyps g) (B U : V g (book k)) (c : V g k) : Prop where
  width : typeSlot k + 500 ≤ M
  line : lin B ∈ Γ
  spec : extend B U c ∈ Γ

private theorem App.add (a : App M Γ B U c) (A : Form g) : App M (A::Γ) B U c :=
  ⟨a.width, .tail _ a.line, .tail _ a.spec⟩

private theorem App.up (a : App M Γ B U c) : App M (more k Γ) (.s B) (.s U) (.s c) := by
  have l := more_mem k a.line
  have e := more_mem k a.spec
  rw [Form.up,linRen] at l
  rw [Form.up,extendRen] at e
  exact ⟨a.width,l,e⟩

private theorem App.ptSpecSize (a : App M Γ B U c) (x : V g k) :
    sz ((pt U x).iffF (topPt B c x)) ≤ M := by
  have := a.width
  have := ptSize U x
  have := topPtSize B c x
  rw [sz_iff]; omega

private theorem App.ltSpecSize (a : App M Γ B U c) (x y : V g k) :
    sz ((lt U x y).iffF (topLt B c x y)) ≤ M := by
  have := a.width
  have := ltSize U x y
  have := topLtSize B c x y
  rw [sz_iff]; omega

private theorem App.putPt (a : App M Γ B U c) (p : RPrv M P 6 Γ (topPt B c x)) :
    RPrv M P 9 Γ (pt U x) :=
  .have' _ (a.ptSpecSize x) (extPt a.spec x) (.iff2 (.head _) (p.thin fun _ i => .tail _ i))

private theorem App.putLt (a : App M Γ B U c) (p : RPrv M P 18 Γ (topLt B c x y)) :
    RPrv M P 21 Γ (lt U x y) :=
  .have' _ (a.ltSpecSize x y) ((extLt a.spec x y).mono (by decide))
    (.iff2 (.head _) (p.thin fun _ i => .tail _ i))

private theorem App.byPt (a : App M Γ B U c) (i : pt U x ∈ Γ)
    (old : RPrv M P (d+10) (pt B x::Γ) F) (last : RPrv M P (d+10) (Eqv x c::Γ) F) :
    RPrv M P (d+13) Γ F := by
  have w := a.width
  refine RPrv.have' _ (Nat.le_trans (topPtSize B c x) (by omega)) ?_ (RPrv.orE (.head _) ?_ ?_)
  · exact RPrv.have' _ (a.ptSpecSize x) ((extPt a.spec x).mono (by omega))
      (.iff1 (.head _) (.hyp (.tail _ i)))
  · exact old.thin (by intro f h; simp only [List.mem_cons] at *; grind only)
  · exact last.thin (by intro f h; simp only [List.mem_cons] at *; grind only)

private theorem App.byLt (a : App M Γ B U c) (i : lt U x y ∈ Γ)
    (old : RPrv M P (d+10) (lt B x y::Γ) F)
    (last : RPrv M P (d+10) (pt B x::Eqv y c::Γ) F) : RPrv M P (d+14) Γ F := by
  have w := a.width
  refine RPrv.have' _ (Nat.le_trans (topLtSize B c x y) (by omega)) ?_
    (RPrv.orE (.head _) ?_ (RPrv.andE (.head _) ?_))
  · exact RPrv.have' _ (a.ltSpecSize x y) ((extLt a.spec x y).mono (by omega))
      (.iff1 (.head _) (.hyp (.tail _ i)))
  · exact (old.thin (by intro f h; simp only [List.mem_cons] at *; grind only)).mono (by omega)
  · exact last.thin (by intro f h; simp only [List.mem_cons] at *; grind only)

private theorem App.byEnds (a : App M Γ B U c) (i : lt B x y ∈ Γ)
    (both : RPrv M P (d+15) (pt B x::pt B y::Γ) F) : RPrv M P (d+17) Γ F := by
  refine RPrv.have' ((pt B x).conj (pt B y)) ?_ ((endsOf a.line i).mono (by omega))
    (RPrv.andE (.head _) ?_)
  · have w := a.width
    have := ptSize B x
    have := ptSize B y
    rw [sz]; omega
  · exact both.thin (by intro f h; simp only [List.mem_cons] at *; grind only)

/-- Every strict predecessor is an old point. -/
private theorem App.predecessor (a : App M Γ B U c) (i : lt U x y ∈ Γ) :
    RPrv M P 22 Γ (pt B x) :=
  a.byLt i ((a.add _).byEnds (.head _) (.hyp (.head _))) (.hyp (.head _))

/-- An old column cannot gain any entries. -/
private theorem App.restrict (a : App M Γ B U c) (p : pt B y ∈ Γ) (i : lt U x y ∈ Γ) :
    RPrv M P 27 Γ (lt B x y) := by
  have w := a.width
  refine a.byLt i (.hyp (.head _)) ?_
  refine RPrv.have' (lt U y c) (Nat.le_trans (ltSize U y c) (by omega)) ?_ ?_
  · refine RPrv.mono (d:=21) (((a.add _).add _).putLt ?_) (by decide)
    exact .orR (.andI (.hyp (.tail _ (.tail _ p))) ((eqRefl c).mono (by decide)))
  · refine RPrv.andE (a:=see U y c) (b:=(Eqv y c).neg) (.head _) ?_
    exact RPrv.negE (a:=Eqv y c) (.tail _ (.head _))
      (.hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private theorem App.atEnds (a : App M Γ B U c) (i : lt U x y ∈ Γ) :
    RPrv M P 21 Γ ((pt U x).conj (pt U y)) := by
  refine a.byLt i ((a.add _).byEnds (.head _) (RPrv.andI ?_ ?_)) (RPrv.andI ?_ ?_)
  · exact ((((a.add _).add _).add _).putPt (.orL (.hyp (.head _)))).mono (by decide)
  · exact ((((a.add _).add _).add _).putPt (.orL (.hyp (.tail _ (.head _))))).mono (by decide)
  · exact (((a.add _).add _).putPt (.orL (.hyp (.head _)))).mono (by decide)
  · exact (((a.add _).add _).putPt (.orR (.hyp (.tail _ (.head _))))).mono (by decide)

private theorem App.atChain (a : App M Γ B U c) (i : lt U x y ∈ Γ) (j : lt U y z ∈ Γ) :
    RPrv M P 30 Γ (lt U x z) := by
  have w := a.width
  refine RPrv.have' _ (Nat.le_trans (ptSize B y) (by omega)) ((a.predecessor j).mono (by decide)) ?_
  refine RPrv.have' _ (Nat.le_trans (ltSize B x y) (by omega))
    (((a.add _).restrict (.head _) (.tail _ i)).mono (by decide)) ?_
  refine RPrv.have' _ (Nat.le_trans (ptSize B x) (by omega))
    ((((a.add _).add _).predecessor (.tail _ (.tail _ i))).mono (by decide)) ?_
  have b := ((a.add (pt B y)).add (lt B x y)).add (pt B x)
  refine b.byLt (.tail _ (.tail _ (.tail _ j))) ?_ ?_
  · refine RPrv.mono (d:=21) ((b.add _).putLt (.orL ?_)) (by decide)
    exact (chainOf (y:=y) (.tail _ b.line) (.tail _ (.tail _ (.head _))) (.head _)).mono (by decide)
  · refine RPrv.mono (d:=21) (((b.add _).add _).putLt (.orR (.andI ?_ ?_))) (by decide)
    · exact .hyp (.tail _ (.tail _ (.head _)))
    · exact .hyp (.tail _ (.head _))

private theorem App.oldTri (a : App M Γ B U c) (i : pt B x ∈ Γ) (j : pt B y ∈ Γ) :
    RPrv M P 30 Γ (tri U x y) := by
  have w := a.width
  refine RPrv.have' _ (Nat.le_trans (triSize B x y) (by omega)) ((triOf a.line i j).mono (by decide)) ?_
  refine RPrv.orE (.head _) (.orL ?_) (.orR (RPrv.orE (.head _) (.orL (.hyp (.head _))) (.orR ?_)))
  · exact (((a.add _).add _).putLt (.orL (.hyp (.head _)))).mono (by decide)
  · exact (((a.add _).add _).add _).putLt (.orL (.hyp (.head _)))

private theorem App.atTri (a : App M Γ B U c) (i : pt U x ∈ Γ) (j : pt U y ∈ Γ) :
    RPrv M P 36 Γ (tri U x y) := by
  have w := a.width
  refine a.byPt i ((a.add _).byPt (.tail _ j) ?_ ?_) ((a.add _).byPt (.tail _ j) ?_ ?_)
  · exact ((a.add _).add _).oldTri (.tail _ (.head _)) (.head _)
  · refine RPrv.orL (RPrv.mono (d:=21) (((a.add _).add _).putLt (.orR ?_)) (by decide))
    exact .andI (.hyp (.tail _ (.head _))) (.hyp (.head _))
  · refine RPrv.orR (RPrv.orR (RPrv.mono (d:=21) (((a.add _).add _).putLt (.orR ?_)) (by decide)))
    exact .andI (.hyp (.head _)) (.hyp (.tail _ (.head _)))
  · refine RPrv.orR (RPrv.orL ?_)
    refine RPrv.have' _ (Nat.le_trans (sz_Eqv c y) (by omega)) ((eqSymm (.head _)).mono (by decide)) ?_
    exact (eqTrans (y:=c) (.tail _ (.tail _ (.head _))) (.head _)).mono (by decide)

/-- The extended graph is a linear order. Freshness is retained in the
    interface with the graph construction, but follows from `extend`. -/
theorem plusLin (w : typeSlot k + 500 ≤ M) (a : lin B ∈ Γ) (e : extend B U c ∈ Γ)
    (h : (pt B c).neg ∈ Γ) : RPrv M P (40*typeSlot k+6000) Γ (lin U) := by
  have _fresh := h
  have b : App M Γ B U c := ⟨w,a,e⟩
  refine RPrv.mono (d:=46) (RPrv.andI ?_ (RPrv.andI ?_ ?_)) (by omega)
  · refine RPrv.allI (RPrv.allI (RPrv.impI ?_))
    exact ((b.up.up.add _).atEnds (.head _)).mono (by decide)
  · refine RPrv.allI (RPrv.allI (RPrv.allI (RPrv.impI (RPrv.impI ?_))))
    exact (((b.up.up.up.add _).add _).atChain (y:=.s .z) (.tail _ (.head _)) (.head _)).mono (by decide)
  · refine RPrv.allI (RPrv.allI (RPrv.impI (RPrv.impI ?_)))
    exact ((b.up.up.add _).add _).atTri (.tail _ (.head _)) (.head _)

/-- Precisely the old field precedes the new point, and all predecessor
    columns of the old field are unchanged. -/
theorem plusPast (w : typeSlot k + 500 ≤ M) (a : lin B ∈ Γ) (e : extend B U c ∈ Γ)
    (h : (pt B c).neg ∈ Γ) : RPrv M P (40*typeSlot k+6000) Γ (fullPast B U c) := by
  have _fresh := h
  have b : App M Γ B U c := ⟨w,a,e⟩
  refine RPrv.mono (d:=38) (RPrv.andI ?_ ?_) (by omega)
  · refine RPrv.allI (RPrv.iffI ?_ ?_)
    · refine RPrv.mono (d:=21) ((b.up.add _).putLt (.orR (.andI (.hyp (.head _)) ?_))) (by decide)
      exact (eqRefl _).mono (by decide)
    · exact ((b.up.add _).predecessor (y:=.s c) (.head _)).mono (by decide)
  · refine RPrv.allI (RPrv.impI (RPrv.andI ?_ (RPrv.allI (RPrv.iffI ?_ ?_))))
    · exact ((b.up.add _).putPt (.orL (.hyp (.head _)))).mono (by decide)
    · exact (((b.up.add _).up.add _).putLt (.orL (.hyp (.head _)))).mono (by decide)
    · have p := more_mem k (Γ:=pt (.s B) .z::more k Γ) (.head _)
      rw [Form.up,ptRen] at p
      exact ((b.up.add _).up.add _).restrict (.tail _ p) (.head _)

#print axioms plusLin
#print axioms plusPast
end FiniteTypes.Birth
