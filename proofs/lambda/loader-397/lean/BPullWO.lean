-- maxilism | CC BY 4.0 for original contributions
import BPull

/- To minimize a test S at one sort, collect its tagged image and minimize
   the latter in the alphabet. The image formula uses only S free. A
   witness for the winning tag works. No uniqueness of tags is needed. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free Ordered
open Ordered.High (wo woRen raiseSlot nilR)
variable {g h : Ctx} {j t : Lev} {R : Rule (cell t)} {u : Le j t}
variable {S : V g (pwr j)} {T : V g (pwr (cell t))} {z : V g (cell t)} {x y : V g j}
variable {M P d : Nat} {Γ : Hyps g}

private def test (u : Le j t) (S : V g (pwr j)) (z : V g (cell t)) :=
  Form.ex j ((tag u (.s z) .z).conj (.mem (.s S) .z))

private def image (u : Le j t) (S : V g (pwr j)) (T : V g (pwr (cell t))) :=
  IsSet T (test u (.s S) .z)

private def beatsAll (R : Rule (cell t)) (T : V g (pwr (cell t))) (z : V g (cell t)) :=
  Form.all (cell t) (((member R .z).conj (.mem (.s T) .z)).imp (labelLe R (.s z) .z))

private def winner (R : Rule (cell t)) (u : Le j t) (S : V g (pwr j)) (x : V g j) :=
  ((field R u x).conj (.mem S x)).conj
    (.all j (((field R u .z).conj (.mem (.s S) .z)).imp (precedes R u (.s x) .z)))

private theorem testRen (u : Le j t) (S : V g (pwr j)) (z : V g (cell t)) (ρ : Ren g h) :
    (test u S z).ren ρ = test u (ρ S) (ρ z) := by
  simp only [test,Form.ren,tagRen]; rfl

private theorem testSize (u : Le j t) (S : V g (pwr j)) (z : V g (cell t)) :
    sz (test u S z) ≤ 7*typeSlot t + 50 := by
  have := raiseSlot u
  have := tagSize u (.s z : V (j::g) (cell t)) .z
  simp only [test,sz]; omega

private theorem winnerRen (R : Rule (cell t)) (u : Le j t) (S : V g (pwr j)) (x : V g j) (ρ : Ren g h) :
    (winner R u S x).ren ρ = winner R u (ρ S) (ρ x) := by
  simp only [winner,Form.ren,allRen,impRen,fieldRen,precedesRen]; rfl

private theorem imageUp (k : Lev) (i : image u S T ∈ Γ) :
    image u (.s S) (.s T) ∈ more k Γ := by
  have e := more_mem k i
  rw [Form.up,image,IsSet_ren,testRen] at e
  exact e

private theorem beatsUp (k : Lev) (a : beatsAll R T z ∈ Γ) :
    beatsAll R (.s T) (.s z) ∈ more k Γ := by
  have e := more_mem k a
  simp only [Form.up,beatsAll,allRen,impRen,Form.ren,memberRen,labelLeRen] at e
  exact e

private theorem gather (u : Le j t) (S : V g (pwr j)) (w : 7*typeSlot t + 100 ≤ M) {F : Form g}
    (p : RPrv M P d (image u (.s S) .z::more (pwr (cell t)) Γ) (F.up (pwr (cell t)))) :
    RPrv M P (d+1) Γ F := by
  let A := test u (.s S) (.z : V (cell t::g) (cell t))
  have lo : Low (typeSlot (cell t)) A := by
    refine ⟨[pwr j], test u (.s .z) .z, put nilR S, ?_, ?_⟩
    · have := raiseSlot u
      simp only [high,typeSlot]; omega
    · rw [testRen]; rfl
  refine RPrv.collectI A lo ?_ ?_
  · have l : sz A ≤ 7*typeSlot t + 50 := testSize _ _ _
    simp only [cell,typeSlot]; omega
  · rw [setDef,show A = test u (.s S) .z from rfl,testRen]
    exact p

private theorem includeTag (i : image u S T ∈ Γ) (a : tag u z x ∈ Γ) (b : Form.mem S x ∈ Γ) :
    RPrv M P 6 Γ (.mem T z) := by
  refine RPrv.setI (a:=test u (.s S) .z) i z ?_
  rw [Form.atV,testRen]
  refine RPrv.exI x ?_
  simp only [Form.atV,Form.ren,tagRen]
  exact .andI (.hyp a) (.hyp b)

private theorem nonemptyImage (i : image u S T ∈ Γ)
    (p : Form.ex j ((field R u .z).conj (.mem (.s S) .z)) ∈ Γ) :
    RPrv M P 13 Γ (.ex (cell t) ((member R .z).conj (.mem (.s T) .z))) := by
  refine RPrv.exE p (RPrv.andE (.head _) ?_)
  simp only [Form.up,Form.ren,memberRen]
  refine RPrv.exE (.head _) (RPrv.andE (.head _) (RPrv.exHere (RPrv.andI (.hyp (.tail _ (.head _))) ?_)))
  have v := imageUp (cell t) (imageUp j i)
  exact (includeTag (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ v)))))) (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).mono (by decide)

private theorem beatsValue (i : image u S T ∈ Γ) (a : tag u z x ∈ Γ) (l : beatsAll R T z ∈ Γ)
    (p : field R u y ∈ Γ) (b : Form.mem S y ∈ Γ) : RPrv M P 16 Γ (precedes R u x y) := by
  refine RPrv.exE p (RPrv.andE (.head _) ?_)
  rw [Form.up,precedesRen]
  refine RPrv.exI (.s z) ?_
  simp only [Form.atV,Form.ren,tagRen,labelLeRen]
  refine RPrv.exI .z ?_
  simp only [Form.atV,Form.ren,tagRen,labelLeRen]
  refine RPrv.andI (.hyp (.tail _ (.tail _ (.tail _ (tagUp (cell t) a))))) (RPrv.andI (.hyp (.head _)) ?_)
  have f := beatsUp (cell t) l
  unfold beatsAll at f
  refine RPrv.allE (.tail _ (.tail _ (.tail _ f))) .z ?_
  simp only [Form.atV,impRen,Form.ren,memberRen,labelLeRen]
  refine RPrv.mp (.head _) (RPrv.andI (.hyp (.tail _ (.tail _ (.head _)))) ?_)
  exact includeTag (.tail _ (.tail _ (.tail _ (.tail _ (imageUp (cell t) i))))) (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (more_mem (cell t) b)))))

private theorem winnerAt (i : image u S T ∈ Γ) (a : tag u z x ∈ Γ) (b : Form.mem S x ∈ Γ)
    (m : member R z ∈ Γ) (l : beatsAll R T z ∈ Γ) : RPrv M P 22 Γ (winner R u S x) := by
  refine RPrv.andI (RPrv.andI ?_ (.hyp b)) (RPrv.allI (RPrv.impI (RPrv.andE (.head _) ?_)))
  · refine RPrv.exI z ?_
    simp only [Form.atV,Form.ren,tagRen,memberRen]
    exact .andI (.hyp a) (.hyp m)
  · exact beatsValue (.tail _ (.tail _ (.tail _ (imageUp j i)))) (.tail _ (.tail _ (.tail _ (tagUp j a))))
      (.tail _ (.tail _ (.tail _ (beatsUp j l)))) (.head _) (.tail _ (.head _))

private theorem recoverWinner (w : 7*typeSlot t+100 ≤ M) (i : image u S T ∈ Γ)
    (m : member R z ∈ Γ) (b : Form.mem T z ∈ Γ) (l : beatsAll R T z ∈ Γ) :
    RPrv M P 26 Γ (.ex j (winner R u (.s S) .z)) := by
  refine RPrv.have' _ (Nat.le_trans (testSize u S z) (by omega)) ?_
    (RPrv.exE (.head _) (RPrv.exHere (RPrv.andE (.head _) ?_)))
  · have p := RPrv.setE (M:=M) (P:=P) (d:=0) (a:=test u (.s S) .z) i z (.hyp b)
    rw [Form.atV,testRen] at p
    exact p.mono (by decide)
  · have f := more_mem j m
    rw [Form.up,memberRen] at f
    exact winnerAt (.tail _ (.tail _ (.tail _ (.tail _ (imageUp j i))))) (.head _) (.tail _ (.head _))
      (.tail _ (.tail _ (.tail _ (.tail _ f)))) (.tail _ (.tail _ (.tail _ (.tail _ (beatsUp j l)))))

private theorem descend (w : 7*typeSlot t+100 ≤ M) (i : image u S T ∈ Γ)
    (o : wo (alphabet R) (ordering R) ∈ Γ)
    (p : Form.ex j ((field R u .z).conj (.mem (.s S) .z)) ∈ Γ) :
    RPrv M P 33 Γ (.ex j (winner R u (.s S) .z)) := by
  unfold wo at o
  refine RPrv.allE o T ?_
  simp only [Form.atV,minRen,Form.ren,alphabetAt,orderingHere,memberRen,labelLeRen]
  unfold minimum Ordered.first
  simp only [Form.ren,memberRen]
  refine RPrv.impE (.head _) ((nonemptyImage (.tail _ i) (.tail _ p)).mono (by decide)) ?_
  refine RPrv.exE (.head _) (RPrv.andE (.head _) (RPrv.andE (.head _) ?_))
  simp only [Form.up,Form.ren,winnerRen]
  exact recoverWinner w (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (imageUp (cell t) i)))))))) (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _))))

private theorem testMin (w : 7*typeSlot t+100 ≤ M) (o : wo (alphabet R) (ordering R) ∈ Γ)
    (p : Form.ex j ((field R u .z).conj (.mem (.s S) .z)) ∈ Γ) :
    RPrv M P 34 Γ (.ex j (winner R u (.s S) .z)) := by
  refine gather u S w ?_
  have a := more_mem (pwr (cell t)) o
  rw [Form.up,woRen] at a
  have b := more_mem (pwr (cell t)) p
  simp only [Form.up,Form.ren,fieldRen] at b
  simp only [Form.up,Form.ren,winnerRen]
  exact descend w (.head _) (.tail _ a) (.tail _ b)

theorem pullWO (u : Le j t) (w : Birth.scale R+500 ≤ M) (o : wo (alphabet R) (ordering R) ∈ Γ) :
    RPrv M P (100*Birth.scale R+6000) Γ (wo (domain R u) (compareOn R u)) := by
  refine RPrv.mono (d:=38) (RPrv.allI ?_) (by omega)
  unfold minimum Ordered.first
  simp only [domainAt,compareHere,Form.ren,fieldRen]
  have a := more_mem (pwr j) o
  rw [Form.up,woRen] at a
  exact RPrv.impI (testMin (u:=u) (S:=.z) (by unfold Birth.scale at w; omega) (.tail _ a) (.head _))

#print axioms pullWO
end FiniteTypes.Birth
