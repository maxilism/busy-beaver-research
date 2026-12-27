-- maxilism | CC BY 4.0 for original contributions
import BRead

/- Join of a chain of valid books, in the restricted calculus. No
   uniqueness assumption on the rule is needed beyond comparability.
   The key step is to pull an edge back to any valid book containing
   its upper endpoint. In particular transitivity needs a witness only
   for the second edge before one uses this step. -/
set_option autoImplicit false
namespace FiniteTypes.Birth
open Lev BBZ.Free
variable {g : Ctx} {k : Lev} {R : Rule k} {B U T : V g (book k)}
variable {x y z : V g k} {M P d : Nat} {Γ : Hyps g}

private theorem ptWidth (w : cost R + 500 ≤ M) (U : V g (book k)) (x : V g k) :
    sz ((pt U x).iffF (member R x)) ≤ M := by
  have a := ptSize U x; have b := memberSize R x
  rw [sz_iff]; unfold cost at w b; omega

private theorem ltWidth (w : cost R + 500 ≤ M) (U : V g (book k)) (x y : V g k) :
    sz ((lt U x y).iffF (edge R x y)) ≤ M := by
  have a := ltSize U x y; have b := edgeSize R x y
  rw [sz_iff]; unfold cost at w b; omega

private theorem inPt (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (a : valid R B ∈ Γ) (i : pt B x ∈ Γ) : RPrv M P 9 Γ (pt U x) := by
  refine RPrv.have' _ (ptWidth w U x) (joinPt j x) ?_
  refine RPrv.iff2 (.head _) (RPrv.exI B ?_)
  simp only [Form.atV,Form.ren,validRen,ptRen]
  exact RPrv.andI (.hyp (.tail _ a)) (.hyp (.tail _ i))

private theorem inLt (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (a : valid R B ∈ Γ) (i : RPrv M P 16 Γ (lt B x y)) : RPrv M P 21 Γ (lt U x y) := by
  refine RPrv.have' _ (ltWidth w U x y) ((joinLt j x y).mono (by decide)) ?_
  refine RPrv.iff2 (.head _) (RPrv.exI B ?_)
  simp only [Form.atV,Form.ren,validRen,ltRen]
  exact RPrv.andI (.hyp (.tail _ a)) (i.thin fun _ h => .tail _ h)

/-- Open either of the existential witnesses (member or edge). -/
private theorem unpack {A C : Form g} {F : Form (book k::g)}
    (w : sz (A.iffF (.ex (book k) ((valid R .z).conj F))) ≤ M)
    (p : RPrv M P 8 Γ (A.iffF (.ex (book k) ((valid R .z).conj F)))) (i : A ∈ Γ)
    (q : ∀ {Δ : Hyps (book k::g)}, (∀ {a : Form g}, a ∈ Γ → a.up (book k) ∈ Δ) →
      valid R .z ∈ Δ → F ∈ Δ → RPrv M P d Δ (C.up (book k))) :
    RPrv M P (d+10) Γ C := by
  refine RPrv.have' _ w (p.mono (by omega)) ?_
  refine RPrv.andE (.head _) (RPrv.impE (.head _) (.hyp (.tail _ (.tail _ (.tail _ i)))) ?_)
  refine RPrv.exE (.head _) (RPrv.andE (.head _) ?_)
  refine RPrv.mono (d:=d) (q ?_ (.head _) (.tail _ (.head _))) (by omega)
  intro _ h
  exact .tail _ (.tail _ (.tail _ (more_mem _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))

private theorem withEnds {C : Form g} (w : cost R + 500 ≤ M)
    (a : valid R B ∈ Γ) (i : lt B x y ∈ Γ)
    (q : ∀ {Δ : Hyps g}, (∀ {b : Form g}, b ∈ Γ → b ∈ Δ) →
      pt B x ∈ Δ → pt B y ∈ Δ → RPrv M P d Δ C) : RPrv M P (d+17) Γ C := by
  refine RPrv.have' ((pt B x).conj (pt B y)) ?_ (RPrv.andE a ?_) (RPrv.andE (.head _) ?_)
  · have h := ptSize B x; have l := ptSize B y
    rw [sz]; unfold cost at w; omega
  · exact (endsOf (.head _) (.tail _ (.tail _ i))).mono (by omega)
  · exact (q (fun h => .tail _ (.tail _ (.tail _ h))) (.head _) (.tail _ (.head _))).mono (by omega)

private theorem joinEndsAt (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (i : lt U x y ∈ Γ) : RPrv M P 37 Γ ((pt U x).conj (pt U y)) := by
  refine unpack (ltWidth w U x y) (joinLt j x y) i ?_
  intro Δ up a e
  have v := up j
  rw [Form.up,joinedRen] at v
  simp only [Form.up,Form.ren,ptRen]
  refine withEnds w a e ?_
  intro _ h s t
  exact RPrv.andI (inPt w (h v) (h a) s) (inPt w (h v) (h a) t)

private theorem initPt (w : typeSlot k + 500 ≤ M) (u : Birth.initial B T ∈ Γ)
    (i : pt B y ∈ Γ) : RPrv M P 6 Γ (pt T y) := by
  refine RPrv.have' _ (Nat.le_trans (agreeSize B T y) (by omega)) (initAt u i) ?_
  exact RPrv.andE (.head _) (.hyp (.head _))

private theorem initCol (w : typeSlot k + 500 ≤ M) (u : Birth.initial B T ∈ Γ)
    (i : pt B y ∈ Γ) (x : V g k) : RPrv M P 7 Γ ((lt B x y).iffF (lt T x y)) := by
  refine RPrv.have' _ (Nat.le_trans (agreeSize B T y) (by omega)) ((initAt u i).mono (by decide)) ?_
  exact RPrv.andE (.head _) (colsAt (.tail _ (.head _)) x)

private theorem cmpWidth (w : typeSlot k + 500 ≤ M) (B T : V g (book k)) :
    sz ((Birth.initial B T).or (Birth.initial T B)) ≤ M := by
  have a := initialSize B T; have b := initialSize T B
  rw [sz_or]; omega

private theorem compatible (w : typeSlot k + 500 ≤ M)
    (c : (Birth.initial B T).or (Birth.initial T B) ∈ Γ)
    (i : pt B y ∈ Γ) (h : pt T y ∈ Γ) (e : lt T x y ∈ Γ) : RPrv M P 10 Γ (lt B x y) := by
  have r := ltSize B x y; have s := ltSize T x y
  apply RPrv.orE c
  · refine RPrv.have' _ ?_ (initCol w (.head _) (.tail _ i) x) ?_
    · rw [sz_iff]; omega
    exact RPrv.iff2 (.head _) (.hyp (.tail _ (.tail _ e)))
  · refine RPrv.have' _ ?_ (initCol w (.head _) (.tail _ h) x) ?_
    · rw [sz_iff]; omega
    exact RPrv.iff1 (.head _) (.hyp (.tail _ (.tail _ e)))

private theorem inTri (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (a : valid R B ∈ Γ) (i : pt B x ∈ Γ) (h : pt B y ∈ Γ) : RPrv M P 32 Γ (tri U x y) := by
  refine RPrv.have' _ (Nat.le_trans (triSize B x y) (by unfold cost at w; omega)) ?_ ?_
  · refine RPrv.andE a ?_
    exact (triOf (.head _) (.tail _ (.tail _ i)) (.tail _ (.tail _ h))).mono (by decide)
  refine RPrv.orE (.head _) (RPrv.orL ?_) (RPrv.orR (RPrv.orE (.head _) (RPrv.orL (.hyp (.head _))) (RPrv.orR ?_)))
  · exact (inLt w (.tail _ (.tail _ j)) (.tail _ (.tail _ a)) (.hyp (.head _))).mono (by decide)
  · exact (inLt w (.tail _ (.tail _ (.tail _ j))) (.tail _ (.tail _ (.tail _ a))) (.hyp (.head _))).mono (by decide)

variable (p : ∀ {h : Ctx} {Δ : Hyps h} {L W : V h (book k)}, valid R L ∈ Δ → valid R W ∈ Δ →
  RPrv M P d Δ ((Birth.initial L W).or (Birth.initial W L)))
include p

/-- Recover an edge of the union in a specified book. The two possible
    initial inclusions give the two directions of the column equation. -/
private theorem pullLt (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (a : valid R B ∈ Γ) (i : pt B y ∈ Γ) (l : lt U x y ∈ Γ) : RPrv M P (d+38) Γ (lt B x y) := by
  have r : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine unpack (ltWidth w U x y) (joinLt j x y) l ?_
  intro Δ up t e
  have b := up a; have h := up i
  rw [Form.up,validRen] at b
  rw [Form.up,ptRen] at h
  rw [Form.up,ltRen]
  refine RPrv.have' _ (cmpWidth r (.s B) .z) ((p b t).mono (by omega)) ?_
  refine withEnds w (.tail _ t) (.tail _ e) ?_
  intro _ m _ n
  exact (compatible r (m (.head _)) (m (.tail _ h)) n (m (.tail _ e))).mono (by omega)

private theorem joinAgree (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (a : valid R B ∈ Γ) (i : pt B y ∈ Γ) : RPrv M P (d+44) Γ (agree B U y) := by
  refine RPrv.andI ((inPt w j a i).mono (by omega)) ?_
  apply RPrv.allI
  have v := more_mem k j; have b := more_mem k a; have h := more_mem k i
  rw [Form.up,joinedRen] at v
  rw [Form.up,validRen] at b
  rw [Form.up,ptRen] at h
  apply RPrv.iffI
  · exact (inLt w (.tail _ v) (.tail _ b) (.hyp (.head _))).mono (by omega)
  · exact pullLt p w (.tail _ v) (.tail _ b) (.tail _ h) (.head _)

/-- The identity map on labels exhibits each valid book as initial. -/
theorem joinInitOf (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ) (a : valid R B ∈ Γ) :
    RPrv M P (d+48) Γ (Birth.initial B U) := by
  apply RPrv.allI
  apply RPrv.impI
  have v := more_mem k j; have b := more_mem k a
  rw [Form.up,joinedRen] at v
  rw [Form.up,validRen] at b
  exact joinAgree p w (.tail _ v) (.tail _ b) (.head _)

private theorem joinChainAt (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (i : lt U x y ∈ Γ) (l : lt U y z ∈ Γ) : RPrv M P (d+66) Γ (lt U x z) := by
  refine unpack (ltWidth w U y z) (joinLt j y z) l ?_
  intro _ up a e
  have v := up j; have h := up i
  rw [Form.up,joinedRen] at v
  rw [Form.up,ltRen] at h ⊢
  refine withEnds w a e ?_
  intro _ m s _
  refine RPrv.have' _ ?_ (pullLt p w (m v) (m a) s (m h)) ?_
  · exact Nat.le_trans (ltSize _ _ _) (by unfold cost at w; omega)
  refine RPrv.mono (d:=21) (inLt w (.tail _ (m v)) (.tail _ (m a)) ?_) (by omega)
  refine RPrv.andE (.tail _ (m a)) ?_
  exact chainOf (.head _) (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (m e))))

/-- Compare the two points inside the larger book. -/
private theorem triFrom (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (a : valid R B ∈ Γ) (i : pt B x ∈ Γ) (b : valid R T ∈ Γ) (h : pt T y ∈ Γ) :
    RPrv M P (d+36) Γ (tri U x y) := by
  have r : typeSlot k + 500 ≤ M := by unfold cost at w; omega
  refine RPrv.have' _ (cmpWidth r B T) ((p a b).mono (by omega)) (RPrv.orE (.head _) ?_ ?_)
  · refine RPrv.have' _ (Nat.le_trans (ptSize T x) (by omega)) ?_ ?_
    · exact (initPt r (.head _) (.tail _ (.tail _ i))).mono (by omega)
    exact (inTri w (.tail _ (.tail _ (.tail _ j))) (.tail _ (.tail _ (.tail _ b)))
      (.head _) (.tail _ (.tail _ (.tail _ h)))).mono (by omega)
  · refine RPrv.have' _ (Nat.le_trans (ptSize B y) (by omega)) ?_ ?_
    · exact (initPt r (.head _) (.tail _ (.tail _ h))).mono (by omega)
    exact (inTri w (.tail _ (.tail _ (.tail _ j))) (.tail _ (.tail _ (.tail _ a)))
      (.tail _ (.tail _ (.tail _ i))) (.head _)).mono (by omega)

private theorem joinTriAt (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ)
    (i : pt U x ∈ Γ) (h : pt U y ∈ Γ) : RPrv M P (d+56) Γ (tri U x y) := by
  refine unpack (ptWidth w U x) (joinPt j x) i ?_
  intro _ up a s
  have v := up j; have t := up h
  rw [Form.up,joinedRen] at v
  rw [Form.up,ptRen] at t
  rw [Form.up,triRen]
  refine unpack (ptWidth w (.s U) (.s y)) (joinPt v (.s y)) t ?_
  intro _ lift b r
  have u := lift v; have c := lift a; have l := lift s
  rw [Form.up,joinedRen] at u
  rw [Form.up,validRen] at c
  rw [Form.up,ptRen] at l
  rw [Form.up,triRen]
  exact triFrom p w u c l b r

omit p in
private theorem upJoined (j : joined R U ∈ Γ) : joined R (.s U) ∈ more k Γ := by
  have v := more_mem k j
  rw [Form.up,joinedRen] at v
  exact v

/-- Comparison of valid books suffices for linearity of their union. -/
theorem joinLinOf (w : cost R + 500 ≤ M) (j : joined R U ∈ Γ) : RPrv M P (d+78) Γ (lin U) := by
  refine RPrv.andI ?_ (RPrv.andI ?_ ?_)
  · refine RPrv.allI (RPrv.allI (RPrv.impI ?_))
    exact (joinEndsAt w (.tail _ (upJoined (upJoined j))) (.head _)).mono (by omega)
  · refine RPrv.allI (RPrv.allI (RPrv.allI (RPrv.impI (RPrv.impI ?_))))
    exact joinChainAt p w (.tail _ (.tail _ (upJoined (upJoined (upJoined j)))))
      (.tail _ (.head _)) (.head _)
  · refine RPrv.allI (RPrv.allI (RPrv.impI (RPrv.impI ?_)))
    exact (joinTriAt p w (.tail _ (.tail _ (upJoined (upJoined j))))
      (.tail _ (.head _)) (.head _)).mono (by omega)

#print axioms joinInitOf
#print axioms joinLinOf
end FiniteTypes.Birth
