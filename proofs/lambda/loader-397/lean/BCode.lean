-- maxilism | CC BY 4.0 for original contributions
import BSize

/- Graph comprehension in the restricted calculus. The free parameters
   of the predicate on pairs must fit at the level of the cells. The
   quantified endpoints of a pair are not additional free parameters. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered Ordered.High
variable {g h l : Ctx} {k : Lev} {M P d W : Nat} {Γ : Hyps g}
variable {U : V g (book k)} {z : V g (cell k)} {x y r s c : V g k}

private abbrev rise (i : Lev) (ρ : Ren h g) : Ren h (i::g) := fun v => .s (ρ v)

private def rel (F : Form (k::k::h)) (ρ : Ren h g) (x y : V g k) :=
  F.ren (put (put ρ x) y)

private theorem relRen (F : Form (k::k::h)) (ρ : Ren h g) (x y : V g k) (σ : Ren g l) :
    (rel F ρ x y).ren σ = rel F (thenR ρ σ) (σ x) (σ y) := by
  unfold rel
  rw [ren_ren]; apply ren_ext
  intro i v; cases v with
  | z => rfl
  | s v => cases v <;> rfl

private def mark (F : Form (k::k::h)) (ρ : Ren h g) (z : V g (cell k)) :=
  Form.ex k (.ex k ((Pair (.s (.s z)) (.s .z) .z).conj
    (rel F (rise k (rise k ρ)) (.s .z) .z)))

private theorem markRen (F : Form (k::k::h)) (ρ : Ren h g) (z : V g (cell k)) (σ : Ren g l) :
    (mark F ρ z).ren σ = mark F (thenR ρ σ) (σ z) := by
  simp only [mark,Form.ren,Pair_ren,relRen]; rfl

private theorem markSize (F : Form (k::k::h)) (ρ : Ren h g) (z : V g (cell k)) :
    sz (mark F ρ z) ≤ max (typeSlot k) (sz F) + 30 := by
  have p := sz_Pair (.s (.s z) : V (k::k::g) (cell k)) (.s .z) .z
  simp only [mark,rel,sz,sz_ren]; omega

private def table (F : Form (k::k::h)) (ρ : Ren h g) (U : V g (book k)) :=
  IsSet U (mark F (rise (cell k) ρ) .z)

variable {F : Form (k::k::h)} {ρ : Ren h g}

private theorem tableUp (i : Lev) (a : table F ρ U ∈ Γ) :
    table F (rise i ρ) (.s U) ∈ more i Γ := by
  have b := more_mem i a
  rw [Form.up,table,IsSet_ren,markRen] at b
  exact b

private theorem collectTable (F : Form (k::k::h)) (ρ : Ren h g)
    (lo : high h ≤ typeSlot (cell k)) (w : max (typeSlot k) (sz F) + 40 ≤ M)
    {b : Form (book k::g)}
    (p : RPrv M P d (table F (rise (book k) ρ) .z::more (book k) Γ) b) :
    RPrv M P (d+2) Γ (.ex (book k) b) := by
  let a := mark F (rise (cell k) ρ) .z
  have low : Low (typeSlot (cell k)) a := by
    refine ⟨h,mark F (wk (cell k)) .z,ρ,lo,?_⟩
    rw [markRen]; rfl
  refine RPrv.collectI a low ?_ (RPrv.exHere ?_)
  · have s := markSize F (rise (cell k) ρ) .z
    unfold a
    simp only [cell,typeSlot] at s ⊢; omega
  · simp only [setDef,a,markRen]
    exact p

/- The forward direction of graph reading uses both projections and
   two instances of structural transport. -/
private theorem transfer (t : typeSlot k ≤ W) (f : sz F ≤ W) (w : W + 40 ≤ M)
    (a : Pair z r s ∈ Γ) (b : Pair z x y ∈ Γ) (u : rel F ρ r s ∈ Γ) :
    RPrv M P (2*W+40) Γ (rel F ρ x y) := by
  refine RPrv.have' (Eqv r x) (by have := sz_Eqv r x; omega)
    ((pairLeft (by omega) a b).mono (by omega)) ?_
  refine RPrv.have' (Eqv s y) (by have := sz_Eqv s y; omega)
    ((pairRight (by omega) (.tail _ a) (.tail _ b)).mono (by omega)) ?_
  refine RPrv.have' (rel F ρ x s) (by rw [rel,sz_ren]; omega) ?_ ?_
  · let A := rel F (rise k ρ) .z (.s s)
    have l : dep A ≤ W := Nat.le_trans (dep_sz _) (by unfold A rel; rw [sz_ren]; exact f)
    have e (v : V g k) : A.atV v = rel F ρ v s := relRen _ _ _ _ _
    rw [← e r] at u
    rw [← e x]
    exact (eqMove A (by omega) (.tail _ (.head _)) (.tail _ (.tail _ u))).mono (by omega)
  · let A := rel F (rise k ρ) (.s x) .z
    have l : dep A ≤ W := Nat.le_trans (dep_sz _) (by unfold A rel; rw [sz_ren]; exact f)
    have e (v : V g k) : A.atV v = rel F ρ x v := relRen _ _ _ _ _
    rw [← e s,← e y]
    exact (eqMove A (by omega) (.tail _ (.head _)) (.head _)).mono (by omega)

private theorem markOut (t : typeSlot k ≤ W) (f : sz F ≤ W) (w : W + 40 ≤ M)
    (a : Pair z x y ∈ Γ) (b : mark F ρ z ∈ Γ) : RPrv M P (2*W+43) Γ (rel F ρ x y) := by
  unfold mark at b
  refine RPrv.exE b (RPrv.exE (.head _) (RPrv.andE (.head _) ?_))
  simp only [Form.up,relRen]
  have j := Pair.mem (j:=k) a
  exact transfer t f w (.head _)
    (.tail _ (.tail _ (.tail _ (Pair.mem (.tail _ j))))) (.tail _ (.head _))

private theorem markIn (a : Pair z x y ∈ Γ) (b : rel F ρ x y ∈ Γ) :
    RPrv M P 3 Γ (mark F ρ z) := by
  unfold mark
  refine RPrv.exI x ?_
  simp only [Form.atV,Form.ren,Pair_ren,relRen]
  refine RPrv.exI y ?_
  simp only [Form.atV,Form.ren,Pair_ren,relRen]
  exact .andI (.hyp a) (.hyp b)

private theorem tableIff (t : typeSlot k ≤ W) (f : sz F ≤ W) (w : W + 40 ≤ M)
    (a : table F ρ U ∈ Γ) (x y : V g k) :
    RPrv M P (2*W+60) Γ ((see U x y).iffF (rel F ρ x y)) := by
  refine RPrv.iffI ?_ ?_
  · unfold see
    refine RPrv.exE (.head _) (RPrv.andE (.head _) ?_)
    rw [Form.up,relRen]
    have j := tableUp (cell k) (.tail (see U x y) a)
    refine RPrv.have' (mark F (rise (cell k) ρ) .z)
      (Nat.le_trans (markSize _ _ _) (by omega)) ?_ ?_
    · unfold table at j
      refine RPrv.mono (d:=4) ?_ (by omega)
      have e : (mark F (rise (cell k) (rise (cell k) ρ)) .z).atV
          (.z : V (cell k::g) (cell k)) = mark F (rise (cell k) ρ) .z := markRen _ _ _ _
      rw [← e]
      exact RPrv.setE (.tail _ (.tail _ (.tail _ j))) .z (.hyp (.tail _ (.head _)))
    · exact (markOut t f w (.tail _ (.head _)) (.head _)).mono (by omega)
  · refine RPrv.have' (.ex (cell k) (Pair .z (.s x) (.s y))) ?_
      ((pairExists x y (by omega)).mono (by omega)) ?_
    · have p := sz_Pair (.z : V (cell k::g) (cell k)) (.s x) (.s y)
      simp only [sz,cell,typeSlot] at p ⊢; omega
    · unfold see
      refine RPrv.exE (.head _) (RPrv.exHere (RPrv.andI (.hyp (.head _)) ?_))
      refine RPrv.mono (d:=7) ?_ (by omega)
      have j := tableUp (cell k) a
      unfold table at j
      refine RPrv.setI (.tail _ (.tail _ (.tail _ j))) .z ?_
      simp only [Form.atV,markRen]
      have e : (rel F ρ x y).up (cell k) = rel F (rise (cell k) ρ) (.s x) (.s y) := relRen _ _ _ _ _
      refine markIn (.head _) ?_
      rw [e]
      exact .tail _ (.tail _ (.head _))

/- A strict relation E and a field D share one graph. The only
   compatibility used to recover them is that E avoids equality. -/
private def bits (E D Q : Form g) := E.or (Q.conj D)

private theorem bitsRen (E D Q : Form g) (σ : Ren g l) :
    (bits E D Q).ren σ = bits (E.ren σ) (D.ren σ) (Q.ren σ) := rfl

private theorem bitsSize (x y : V g k) (t : typeSlot k ≤ W) {E D : Form g}
    (e : sz E ≤ W+150) (u : sz D ≤ W+150) :
    sz (bits E D (Eqv x y)) ≤ W+160 := by
  have h := sz_Eqv x y
  simp only [bits,sz_or,sz]; omega

variable {E D : Form g}

private theorem readPt (t : typeSlot k ≤ W) (w : W+500 ≤ M)
    (e : sz E ≤ W+150) (u : sz D ≤ W+150)
    (p : RPrv M P d Γ ((see U x x).iffF (bits E D (Eqv x x))))
    (n : RPrv M P d (E::Γ) (Eqv x x).neg) :
    RPrv M P (d+20) Γ ((pt U x).iffF D) := by
  have h := bitsSize x x t e u
  have b := seeSize U x x
  have q := sz_Eqv x x
  refine RPrv.have' _ (by rw [sz_iff]; omega) (p.mono (by omega)) (RPrv.iffI ?_ ?_)
  · refine RPrv.have' (bits E D (Eqv x x)) (by omega)
      (RPrv.iff1 (.tail _ (.head _)) (.hyp (.head _))) ?_
    unfold bits
    refine RPrv.orE (.head _) ?_ (RPrv.andE (.head _) (.hyp (.tail _ (.head _))))
    refine RPrv.have' (Eqv x x).neg (by rw [sz]; omega) ((n.thin ?_).mono (by omega))
      (RPrv.negE (.head _) ((eqRefl _).mono (by omega)))
    intro a i; rcases List.mem_cons.mp i with rfl|i
    · exact .head _
    · exact .tail _ (.tail _ (.tail _ (.tail _ i)))
  · exact RPrv.iff2 (.tail _ (.head _))
      (RPrv.orR (RPrv.andI ((eqRefl _).mono (by omega)) (.hyp (.head _))))

private theorem readLt (t : typeSlot k ≤ W) (w : W+500 ≤ M)
    (e : sz E ≤ W+150) (u : sz D ≤ W+150)
    (p : RPrv M P d Γ ((see U x y).iffF (bits E D (Eqv x y))))
    (n : RPrv M P d (E::Γ) (Eqv x y).neg) :
    RPrv M P (d+20) Γ ((lt U x y).iffF E) := by
  have h := bitsSize x y t e u
  have b := seeSize U x y
  refine RPrv.have' _ (by rw [sz_iff]; omega) (p.mono (by omega)) (RPrv.iffI ?_ ?_)
  · unfold lt
    refine RPrv.andE (.head _) ?_
    refine RPrv.have' (bits E D (Eqv x y)) (by omega)
      (RPrv.iff1 (.tail _ (.tail _ (.tail _ (.head _)))) (.hyp (.head _))) ?_
    unfold bits
    refine RPrv.orE (.head _) (.hyp (.head _)) (RPrv.andE (.head _) ?_)
    exact RPrv.negE (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.hyp (.head _))
  · refine RPrv.andI (RPrv.iff2 (.tail _ (.head _)) (RPrv.orL (.hyp (.head _))))
      ((n.thin ?_).mono (by omega))
    intro a i; rcases List.mem_cons.mp i with rfl|i
    · exact .head _
    · exact .tail _ (.tail _ i)

variable {R : Rule k}

private theorem edgeNe (a : edge R x y ∈ Γ) : RPrv M P 3 Γ (Eqv x y).neg := by
  unfold edge lt at a
  refine RPrv.exE a (RPrv.andE (.head _) (RPrv.andE (.tail _ (.head _)) ?_))
  rw [Form.up,Form.ren,Eqv_ren]
  exact .hyp (.tail _ (.head _))

private theorem extraNe (w : cost R + 500 ≤ M) (h : (member R c).neg ∈ Γ)
    (a : extraLt R c x y ∈ Γ) : RPrv M P (2*cost R+500) Γ (Eqv x y).neg := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  unfold extraLt at a
  refine RPrv.orE a ((edgeNe (.head _)).mono (by omega)) ?_
  refine RPrv.andE (.head _) (RPrv.negI ?_)
  refine RPrv.negE (.tail _ (.tail _ (.tail _ (.tail _ h)))) ?_
  refine RPrv.have' (Eqv x c) (by have := sz_Eqv x c; omega)
    ((eqTrans (y:=y) (.head _) (.tail _ (.tail _ (.head _)))).mono (by omega)) ?_
  let A := member R (.z : V (k::g) k)
  have l : dep A ≤ cost R + 150 := Nat.le_trans (dep_sz _) (memberSize _ _)
  have q (v : V g k) : A.atV v = member R v := memberRen _ _ _
  rw [← q x,← q c]
  exact (eqMove A (by omega) (.head _) (.tail _ (.tail _ (.head _)))).mono (by omega)

/- Closed union: both the domain and the edges refer directly to
   candidate books. No book parameter is used in collection. -/
private def jGraph (R : Rule k) : Form [k,k] :=
  bits (edge R (.s .z) .z) (member R (.s .z)) (Eqv (.s .z) .z)

private theorem jSize (R : Rule k) : sz (jGraph R) ≤ cost R + 160 :=
  bitsSize _ _ (Nat.le_max_left _ _) (edgeSize _ _ _) (memberSize _ _)

private theorem jRead {σ : Ren [] g} (w : cost R + 500 ≤ M)
    (a : table (jGraph R) σ U ∈ Γ) (x y : V g k) :
    RPrv M P (2*cost R+500) Γ
      ((see U x y).iffF (bits (edge R x y) (member R x) (Eqv x y))) := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  have p := tableIff (P:=P) (by omega) (jSize R) (by omega : cost R+160+40 ≤ M) a x y
  simp only [rel,jGraph,bitsRen,edgeRen,memberRen,Eqv_ren] at p
  exact p.mono (by omega)

theorem joinExists (R : Rule k) (w : cost R + 500 ≤ M) :
    RPrv M P (40*cost R+6000) Γ (.ex (book k) (joined R .z)) := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  refine RPrv.mono (d:=2*cost R+527) ?_ (by omega)
  refine collectTable (jGraph R) nilR (by simp only [high]; omega)
    (by have := jSize R; omega) ?_
  unfold joined
  refine RPrv.andI (RPrv.allI ?_) (RPrv.allI (RPrv.allI ?_))
  · refine RPrv.mono (d:=2*cost R+520) ?_ (by omega)
    refine readPt t w (edgeSize R _ _) (memberSize R _) (jRead w (tableUp k (.head _)) .z .z) ?_
    exact (edgeNe (.head _)).mono (by omega)
  · refine readLt t w (edgeSize R _ _) (memberSize R _)
      (jRead w (tableUp k (tableUp k (.head _))) (.s .z) .z) ?_
    exact (edgeNe (.head _)).mono (by omega)

/- Extension: c is the sole free parameter of the graph predicate.
   Freshness keeps the new edges off the diagonal. -/
private def aGraph (R : Rule k) : Form [k,k,k] :=
  bits (extraLt R (.s (.s .z)) (.s .z) .z) (extra R (.s (.s .z)) (.s .z)) (Eqv (.s .z) .z)

private theorem aSize (R : Rule k) : sz (aGraph R) ≤ cost R + 160 :=
  bitsSize _ _ (Nat.le_max_left _ _) (extraLtSize _ _ _ _) (extraSize _ _ _)

private theorem aRead {σ : Ren [k] g} (w : cost R + 500 ≤ M)
    (a : table (aGraph R) σ U ∈ Γ) (x y : V g k) :
    RPrv M P (2*cost R+500) Γ
      ((see U x y).iffF (bits (extraLt R (σ .z) x y) (extra R (σ .z) x) (Eqv x y))) := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  have p := tableIff (P:=P) (by omega) (aSize R) (by omega : cost R+160+40 ≤ M) a x y
  simp only [rel,aGraph,bitsRen,extraLtRen,extraRen,Eqv_ren] at p
  exact p.mono (by omega)

private theorem freshUp (i : Lev) (h : (member R c).neg ∈ Γ) :
    (member R (.s c)).neg ∈ more i Γ := by
  have a := more_mem i h
  rw [Form.up,Form.ren,memberRen] at a
  exact a

theorem addExists (R : Rule k) (c : V g k) (w : cost R + 500 ≤ M) (h : (member R c).neg ∈ Γ) :
    RPrv M P (40*cost R+6000) Γ (.ex (book k) (added R (.s c) .z)) := by
  have t : typeSlot k ≤ cost R := Nat.le_max_left _ _
  refine RPrv.mono (d:=2*cost R+527) ?_ (by omega)
  refine collectTable (aGraph R) (put nilR c) (by simp only [high,typeSlot]; omega)
    (by have := aSize R; omega) ?_
  unfold added
  refine RPrv.andI (RPrv.allI ?_) (RPrv.allI (RPrv.allI ?_))
  · refine RPrv.mono (d:=2*cost R+520) ?_ (by omega)
    refine readPt t w (extraLtSize R _ _ _) (extraSize R _ _) (aRead w (tableUp k (.head _)) .z .z) ?_
    exact extraNe w (.tail _ (freshUp k (.tail _ (freshUp (book k) h)))) (.head _)
  · refine readLt t w (extraLtSize R _ _ _) (extraSize R _ _)
      (aRead w (tableUp k (tableUp k (.head _))) (.s .z) .z) ?_
    exact extraNe w (.tail _ (freshUp k (freshUp k (.tail _ (freshUp (book k) h))))) (.head _)

#print axioms joinExists
#print axioms addExists
end FiniteTypes.Birth
