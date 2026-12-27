-- maxilism | CC BY 4.0 for original contributions
import BRead

/- Minima in an initial suborder are already minima in the full order.
   For the comparison test the other presentation T is completely arbitrary:
   agreement with T depends only on the predecessor column of a label. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
open Ordered (impRen)
variable {g : Ctx} {k : Lev} {R : Rule k} {B U T : V g (book k)} {S : V g (pwr k)}
  {x z c : V g k} {M P d : Nat} {Γ : Hyps g}

private theorem useCol {q : Form g} (a : cols B U x x ∈ Γ) (z : V g k)
    (p : RPrv M P d ((lt B z x).iffF (lt U z x)::Γ) q) : RPrv M P (d+2) Γ q := by
  unfold cols at a
  refine RPrv.allE a z ?_
  simp only [Form.atV,Form.iffF,Form.ren,impRen,ltRen]
  exact p

private theorem colStep (a : cols B U x x ∈ Γ) (b : cols B T x x ∈ Γ) :
    RPrv M P 15 Γ (cols U T x x) := by
  have au := more_mem k a
  have bu := more_mem k b
  simp only [Form.up,colsRen] at au bu
  refine RPrv.allI (useCol au .z (useCol (.tail _ bu) .z (RPrv.iffI ?_ ?_)))
  · exact .iff1 (.tail _ (.head _)) (.iff2 (.tail _ (.tail _ (.head _))) (.hyp (.head _)))
  · exact .iff1 (.tail _ (.tail _ (.head _))) (.iff2 (.tail _ (.head _)) (.hyp (.head _)))

private theorem colChain (a : cols B U x x ∈ Γ) (b : cols U T x x ∈ Γ) :
    RPrv M P 15 Γ (cols B T x x) := by
  have au := more_mem k a
  have bu := more_mem k b
  simp only [Form.up,colsRen] at au bu
  refine RPrv.allI (useCol au .z (useCol (.tail _ bu) .z (RPrv.iffI ?_ ?_)))
  · exact .iff1 (.tail _ (.head _)) (.iff1 (.tail _ (.tail _ (.head _))) (.hyp (.head _)))
  · exact .iff2 (.tail _ (.tail _ (.head _))) (.iff2 (.tail _ (.head _)) (.hyp (.head _)))

private theorem agreePush (a : agree B U x ∈ Γ) (b : agree B T x ∈ Γ) :
    RPrv M P 18 Γ (agree U T x) := by
  refine RPrv.andE a (RPrv.andE (.tail _ (.tail _ b)) (RPrv.andI (.hyp (.head _)) ?_))
  exact colStep (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))

private theorem badPush (a : agree B U x ∈ Γ) (b : bad B T x ∈ Γ) :
    RPrv M P 23 Γ (bad U T x) := by
  refine RPrv.andE b (RPrv.andE (.tail _ (.tail _ a)) (RPrv.andI (.hyp (.head _)) ?_))
  refine RPrv.negI (RPrv.negE (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_)
  refine RPrv.andE (.head _) (RPrv.andI (.hyp (.head _)) ?_)
  exact (colChain (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))).mono (by decide)

private theorem badPull (a : agree B U x ∈ Γ) (b : bad U T x ∈ Γ) (p : pt B x ∈ Γ) :
    RPrv M P 23 Γ (bad B T x) := by
  refine RPrv.andE b (RPrv.andI (.hyp (.tail _ (.tail _ p))) (RPrv.negI ?_))
  refine RPrv.negE (.tail _ (.tail _ (.head _))) ?_
  exact (agreePush (.tail _ (.tail _ (.tail _ a))) (.head _)).mono (by decide)

private theorem belowPull (a : agree B U x ∈ Γ) (b : lt U z x ∈ Γ) :
    RPrv M P 6 Γ (lt B z x) := by
  refine RPrv.andE a (useCol (.tail _ (.head _)) z (RPrv.iff2 (.head _) ?_))
  exact RPrv.hyp (.tail _ (.tail _ (.tail _ b)))

private theorem earlierPt (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ) (b : lt B z x ∈ Γ) :
    RPrv M P 16 Γ (pt B z) := by
  refine RPrv.have' ((pt B z).conj (pt B x)) ?_ (endsOf l b) (.andE (.head _) (.hyp (.head _)))
  have := ptSize B z
  have := ptSize B x
  rw [sz]; omega

private theorem pastPoint (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ)
    (i : Birth.initial B U ∈ Γ) (a : agree B U x ∈ Γ) (b : past B T x ∈ Γ)
    (e : lt U z x ∈ Γ) : RPrv M P 30 Γ (agree U T z) := by
  refine RPrv.have' (lt B z x) (by have := ltSize B z x; omega) ((belowPull a e).mono (by decide)) ?_
  refine RPrv.have' (pt B z) (by have := ptSize B z; omega)
    ((earlierPt w (.tail _ l) (.head _)).mono (by decide)) ?_
  refine RPrv.have' (agree B U z) (by have := agreeSize B U z; omega)
    ((initAt (.tail _ (.tail _ i)) (.head _)).mono (by decide)) ?_
  refine RPrv.have' (agree B T z) (by have := agreeSize B T z; omega)
    ((pastAt (.tail _ (.tail _ (.tail _ b))) (.tail _ (.tail _ (.head _)))).mono (by decide)) ?_
  exact (agreePush (.tail _ (.head _)) (.head _)).mono (by decide)

private theorem pastPush (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ)
    (i : Birth.initial B U ∈ Γ) (a : agree B U x ∈ Γ) (b : past B T x ∈ Γ) :
    RPrv M P 34 Γ (past U T x) := by
  have lu := more_mem k l
  have iu := more_mem k i
  have au := more_mem k a
  have bu := more_mem k b
  simp only [Form.up,linRen,initialRen,agreeRen,pastRen] at lu iu au bu
  exact .allI (.impI (pastPoint w (.tail _ lu) (.tail _ iu) (.tail _ au) (.tail _ bu) (.head _)))

private theorem earlyPush (w : typeSlot k + 500 ≤ M) (l : lin B ∈ Γ)
    (i : Birth.initial B U ∈ Γ) (a : early B T x ∈ Γ) : RPrv M P 40 Γ (early U T x) := by
  refine RPrv.andE a (RPrv.andE (.head _) ?_)
  refine RPrv.have' (agree B U x) (by have := agreeSize B U x; omega)
    ((initAt (by inn) (.head _)).mono (by decide)) (RPrv.andI ?_ ?_)
  · exact (badPush (.head _) (.tail _ (.tail _ (.tail _ (.head _))))).mono (by decide)
  · exact (pastPush w (by inn) (by inn) (.head _) (by inn)).mono (by decide)

private def noneBefore (B : V g (book k)) (S : V g (pwr k)) (x : V g k) :=
  Form.all k ((lt (.s B) .z (.s x)).imp (Form.mem (.s S) .z).neg)

private theorem nonePush (a : agree B U x ∈ Γ) (b : noneBefore B S x ∈ Γ) :
    RPrv M P 14 Γ (noneBefore U S x) := by
  have au := more_mem k a
  have bu := more_mem k b
  simp only [Form.up,agreeRen] at au
  simp only [noneBefore,Form.up,Ordered.allRen,impRen,Form.ren,ltRen] at bu
  refine RPrv.allI (RPrv.impI (RPrv.allE (.tail _ bu) .z ?_))
  simp only [Form.atV,impRen,Form.ren,ltRen]
  exact .mp (.head _) ((belowPull (.tail _ (.tail _ au)) (.tail _ (.head _))).mono (by decide))

private theorem firstPush (w : typeSlot k + 500 ≤ M) (i : Birth.initial B U ∈ Γ)
    (a : first B S x ∈ Γ) : RPrv M P 20 Γ (first U S x) := by
  refine RPrv.andE a (RPrv.andE (.head _) ?_)
  refine RPrv.have' (agree B U x) (by have := agreeSize B U x; omega)
    ((initAt (by inn) (.head _)).mono (by decide)) (RPrv.andI ?_ ?_)
  · exact .andI (.andE (.head _) (.hyp (.head _))) (.hyp (.tail _ (.tail _ (.head _))))
  · exact (nonePush (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).mono (by decide)

/- The two local-to-global statements: a witness in any valid initial
   suborder suffices. Neither statement uses the rule or the union. -/
private theorem leastBad (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (i : Birth.initial B U ∈ Γ) (p : pt B x ∈ Γ) (b : bad U T x ∈ Γ) :
    RPrv M P 60 Γ (.ex k (early (.s U) (.s T) .z)) := by
  refine RPrv.have' (compareTest B) (by have := compareTestSize B; omega)
    ((cmpOf a).mono (by decide)) (RPrv.allE (.head _) T ?_)
  simp only [Form.atV,impRen,Form.ren,badRen,earlyRen]
  refine RPrv.impE (.head _) (RPrv.exI x ?_) (RPrv.exE (.head _) (RPrv.exHere ?_))
  · simp only [Form.atV,badRen]
    refine RPrv.have' (agree B U x) (by have := agreeSize B U x; omega)
      ((initAt (by inn) (by inn)).mono (by decide)) ?_
    exact (badPull (.head _) (by inn) (by inn)).mono (by decide)
  · have au := more_mem k a
    have iu := more_mem k i
    simp only [Form.up,validRen,initialRen] at au iu
    refine RPrv.andE (.tail _ (.tail _ (.tail _ (.tail _ au)))) ?_
    exact (earlyPush w (.head _) (by inn) (.tail _ (.tail _ (.head _)))).mono (by decide)

private theorem leastHit (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (i : Birth.initial B U ∈ Γ) (p : pt B x ∈ Γ) (b : Form.mem S x ∈ Γ) :
    RPrv M P 60 Γ (.ex k (first (.s U) (.s S) .z)) := by
  refine RPrv.have' (minTest B) (by have := minTestSize B; omega)
    ((minOf a).mono (by decide)) (RPrv.allE (.head _) S ?_)
  simp only [Form.atV,impRen,Form.ren,hitRen,firstRen]
  refine RPrv.impE (.head _) (RPrv.exI x ?_) (RPrv.exE (.head _) (RPrv.exHere ?_))
  · simp only [Form.atV,hitRen]
    exact .andI (.hyp (by inn)) (.hyp (by inn))
  · have iu := more_mem k i
    simp only [Form.up,initialRen] at iu
    exact (firstPush w (.tail _ (.tail _ (.tail _ (.tail _ iu)))) (.head _)).mono (by decide)

/- Union: it is enough to know that all valid books are initial in U. -/
private theorem withOrigin {C : Form g} (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (p : ∀ {h : Ctx} {Δ : Hyps h} {B U : V h (book k)}, joined R U ∈ Δ → valid R B ∈ Δ →
      RPrv M P d Δ (Birth.initial B U)) (u : pt U x ∈ Γ)
    (q : RPrv M P 60 (Birth.initial .z (.s U)::valid R .z::pt .z (.s x)::more (book k) Γ)
      (C.up (book k))) : RPrv M P (d+100) Γ C := by
  have wk : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  have ms := memberSize R x
  refine RPrv.have' (member R x) (by omega) ?_ (RPrv.exE (.head _) (RPrv.andE (.head _) ?_))
  · refine RPrv.have' ((pt U x).iffF (member R x)) ?_ ((joinPt j x).mono (by omega)) ?_
    · have := ptSize U x; rw [sz_iff]; omega
    · exact .iff1 (.head _) (.hyp (.tail _ u))
  · have ju := more_mem (book k) j
    simp only [Form.up,joinedRen] at ju
    refine RPrv.have' (Birth.initial .z (.s U)) ?_ ?_ ?_
    · have := initialSize (.z : V (book k::g) (book k)) (.s U); omega
    · exact (p (.tail _ (.tail _ (.tail _ (.tail _ ju)))) (.head _)).mono (by omega)
    · refine (q.thin ?_).mono (by omega)
      intro f h; simp only [more,List.map_cons,List.mem_cons] at h ⊢; grind only

theorem joinTests (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (p : ∀ {h : Ctx} {Δ : Hyps h} {B U : V h (book k)}, joined R U ∈ Δ → valid R B ∈ Δ →
      RPrv M P d Δ (Birth.initial B U)) :
    RPrv M P (d+40*cost R+6000) Γ ((compareTest U).conj (minTest U)) := by
  have wk : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine RPrv.mono (d:=d+107) (RPrv.andI ?_ ?_) (by omega)
  · have ju := more_mem k (more_mem (book k) j)
    simp only [Form.up,joinedRen] at ju
    refine RPrv.allI (RPrv.impI (RPrv.exE (.head _) (RPrv.andE (.head _) ?_)))
    refine withOrigin w (.tail _ (.tail _ (.tail _ (.tail _ ju)))) p (.head _) ?_
    simp only [more,List.map_cons,Form.up,Form.ren,badRen,earlyRen]
    exact leastBad wk (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.head _))) (by inn)
  · have ju := more_mem k (more_mem (pwr k) j)
    simp only [Form.up,joinedRen] at ju
    refine RPrv.allI (RPrv.impI (RPrv.exE (.head _) (RPrv.andE (.head _) ?_)))
    refine withOrigin w (.tail _ (.tail _ (.tail _ (.tail _ ju)))) p (.head _) ?_
    simp only [more,List.map_cons,Form.up,Form.ren,firstRen]
    exact leastHit wk (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.head _))) (by inn)

#print axioms joinTests
/- Append: every strict predecessor in U belongs to B. If the requested
   minimum did not exist in U, no strict predecessor could qualify, by
   the local-to-global statements. Thus the given point itself works.
   We never have to decide whether that point is old or equal to c. -/
private theorem oldPoint (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (u : lt U z x ∈ Γ) : RPrv M P 30 Γ (pt B z) := by
  have ts := topLtSize B c z x
  refine RPrv.have' (topLt B c z x) (by omega) ?_
    (RPrv.orE (.head _) ?_ (.andE (.head _) (.hyp (.head _))))
  · refine RPrv.have' ((lt U z x).iffF (topLt B c z x)) ?_ ((extLt e z x).mono (by decide)) ?_
    · have := ltSize U z x; rw [sz_iff]; omega
    · exact .iff1 (.head _) (.hyp (.tail _ u))
  · refine RPrv.andE (.tail _ (.tail _ a)) ?_
    exact (earlierPt w (.head _) (.tail _ (.tail _ (.head _)))).mono (by decide)

private theorem agreeEarlier (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (i : Birth.initial B U ∈ Γ)
    (n : (Form.ex k (early (.s U) (.s T) .z)).neg ∈ Γ) (u : lt U z x ∈ Γ) :
    RPrv M P 70 Γ (agree U T z) := by
  refine RPrv.have' (pt B z) (by have := ptSize B z; omega) ((oldPoint w a e u).mono (by decide)) ?_
  refine RPrv.have' (agree B U z) (by have := agreeSize B U z; omega)
    ((initAt (.tail _ i) (.head _)).mono (by decide)) ?_
  refine RPrv.contra ?_ (by have := agreeSize U T z; omega)
  refine RPrv.have' (bad U T z) (by have := badSize U T z; omega)
    (.andI (.andE (.tail _ (.head _)) (.hyp (.head _))) (.hyp (.head _))) ?_
  refine RPrv.negE (.tail _ (.tail _ (.tail _ (.tail _ n)))) ?_
  exact (leastBad w (R:=R) (B:=B) (by inn) (by inn) (by inn) (.head _)).mono (by decide)

private theorem absentEarlier (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (i : Birth.initial B U ∈ Γ)
    (n : (Form.ex k (first (.s U) (.s S) .z)).neg ∈ Γ) (u : lt U z x ∈ Γ) :
    RPrv M P 70 Γ (Form.mem S z).neg := by
  refine RPrv.have' (pt B z) (by have := ptSize B z; omega) ((oldPoint w a e u).mono (by decide)) ?_
  refine RPrv.negI (RPrv.negE (.tail _ (.tail _ n)) ?_)
  exact (leastHit w (.tail _ (.tail _ a)) (.tail _ (.tail _ i)) (.tail _ (.head _)) (.head _)).mono (by decide)

private theorem plusBad (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (i : Birth.initial B U ∈ Γ) (b : bad U T x ∈ Γ) :
    RPrv M P 90 Γ (.ex k (early (.s U) (.s T) .z)) := by
  have s := earlySize (.s U : V (k::g) (book k)) (.s T) .z
  have au := more_mem k a
  have eu := more_mem k e
  have iu := more_mem k i
  simp only [Form.up,validRen,extendRen,initialRen] at au eu iu
  refine RPrv.contra (RPrv.exI x ?_) (by rw [sz]; omega)
  simp only [Form.atV,earlyRen]
  refine RPrv.andI (.hyp (.tail _ b)) (RPrv.allI (RPrv.impI ?_))
  simp only [more,List.map_cons,Form.up,Form.ren,earlyRen]
  exact (agreeEarlier w (.tail _ (.tail _ au)) (.tail _ (.tail _ eu)) (.tail _ (.tail _ iu))
    (.tail _ (.head _)) (.head _)).mono (by decide)

private theorem plusHit (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (i : Birth.initial B U ∈ Γ) (b : hit U S x ∈ Γ) :
    RPrv M P 90 Γ (.ex k (first (.s U) (.s S) .z)) := by
  have s := firstSize (.s U : V (k::g) (book k)) (.s S) .z
  have au := more_mem k a
  have eu := more_mem k e
  have iu := more_mem k i
  simp only [Form.up,validRen,extendRen,initialRen] at au eu iu
  refine RPrv.contra (RPrv.exI x ?_) (by rw [sz]; omega)
  simp only [Form.atV,firstRen]
  refine RPrv.andI (.hyp (.tail _ b)) (RPrv.allI (RPrv.impI ?_))
  simp only [more,List.map_cons,Form.up,Form.ren,firstRen]
  exact (absentEarlier w (.tail _ (.tail _ au)) (.tail _ (.tail _ eu)) (.tail _ (.tail _ iu))
    (.tail _ (.head _)) (.head _)).mono (by decide)

private theorem appendTests (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (i : Birth.initial B U ∈ Γ) :
    RPrv M P 96 Γ ((compareTest U).conj (minTest U)) := by
  refine RPrv.andI ?_ ?_
  · have au := more_mem k (more_mem (book k) a)
    have eu := more_mem k (more_mem (book k) e)
    have iu := more_mem k (more_mem (book k) i)
    simp only [Form.up,validRen,extendRen,initialRen] at au eu iu
    refine RPrv.allI (RPrv.impI (RPrv.exE (.head _) ?_))
    simp only [Form.up,Form.ren,earlyRen]
    exact plusBad w (.tail _ (.tail _ au)) (.tail _ (.tail _ eu)) (.tail _ (.tail _ iu)) (.head _)
  · have au := more_mem k (more_mem (pwr k) a)
    have eu := more_mem k (more_mem (pwr k) e)
    have iu := more_mem k (more_mem (pwr k) i)
    simp only [Form.up,validRen,extendRen,initialRen] at au eu iu
    refine RPrv.allI (RPrv.impI (RPrv.exE (.head _) ?_))
    simp only [Form.up,Form.ren,firstRen]
    exact plusHit w (.tail _ (.tail _ au)) (.tail _ (.tail _ eu)) (.tail _ (.tail _ iu)) (.head _)

theorem plusTests (w : typeSlot k + 500 ≤ M) (a : valid R B ∈ Γ)
    (e : extend B U c ∈ Γ) (i : fullPast B U c ∈ Γ) :
    RPrv M P (40*typeSlot k+6000) Γ ((compareTest U).conj (minTest U)) := by
  refine RPrv.mono (d:=97) (RPrv.andE i ?_) (by omega)
  exact appendTests w (.tail _ (.tail _ a)) (.tail _ (.tail _ e)) (.tail _ (.head _))

#print axioms plusTests
end FiniteTypes.Birth
