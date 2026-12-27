-- maxilism | CC BY 4.0 for original contributions
import Cutoff

set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g : Ctx} {M P d : Nat} {Γ : Hyps g}

def links (A B C : Form (n::g)) := Form.all n (A.imp (B.imp C))

theorem composeUpto (A B C : Form (n::g)) (k x y : VN g)
    (ab : links A B C ∈ Γ) (a : upto A x ∈ Γ) (b : upto B y ∈ Γ)
    (kx : RPrv M P 0 Γ (leN k x)) (ky : RPrv M P 0 Γ (leN k y)) :
    RPrv M P 15 Γ (upto C k) := by
  refine RPrv.have' (leN k x) (Nat.zero_le _) (kx.mono (by decide)) ?_
  refine RPrv.have' (leN k y) (Nat.zero_le _) ((ky.thin fun _ j => .tail _ j).mono (by decide)) ?_
  apply uptoI
  refine RPrv.allE (a:=(A.imp (B.imp C)).ren (keepArg n n))
    (.tail _ (more_mem n (.tail _ (.tail _ ab)))) .z ?_
  rw [again]
  refine RPrv.impE (.head _) ?_ (RPrv.mp (.head _) ?_)
  · rw [← again A]
    refine atIndex (push A) .z (.s x)
      (.tail _ (.tail _ (more_mem n (.tail _ (.tail _ a))))) ?_
    exact RPrv.arith fun _ r => Nat.lt_of_lt_of_le (r _ (.tail _ (.head _)))
      (r _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [← again B]
    refine atIndex (push B) .z (.s y)
      (.tail _ (.tail _ (.tail _ (more_mem n (.tail _ (.tail _ b)))))) ?_
    exact RPrv.arith fun _ r => Nat.lt_of_lt_of_le (r _ (.tail _ (.tail _ (.head _))))
      (r _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- Compare p with q, q with r and p with r using A, B, C.
    U, V, W are the reverse directions. Use the shorter of the two witnesses. -/
theorem joinMarks (A B C U V W : Form (n::g)) (j x y : VN g) (l : 1 ≤ M)
    (ab : links A B C ∈ Γ) (bw : links B W U ∈ Γ) (wa : links W A V ∈ Γ)
    (a : upto A x ∈ Γ) (u : (upto U x).imp (leN j x) ∈ Γ)
    (b : upto B y ∈ Γ) (v : (upto V y).imp (leN j y) ∈ Γ) :
    RPrv M P 22 Γ (race C W j) := by
  refine numCases (fun r => r x ≤ r y) (fun r => r y ≤ r x)
    (fun _ => Nat.le_total _ _) l ?_ ?_
  · refine raceI C W j x ?_ (RPrv.mp (.tail _ (.tail _ u)) ?_)
    · exact (composeUpto A B C x x y (.tail _ ab) (.tail _ a) (.tail _ b)
        (.arith fun _ _ => Nat.le_refl _) (.hyp (.head _))).mono (by decide)
    · exact composeUpto B W U x y x (.tail _ (.tail _ bw)) (.tail _ (.tail _ b))
        (.head _) (.hyp (.tail _ (.head _))) (.arith fun _ _ => Nat.le_refl _)
  · refine raceI C W j y ?_ (RPrv.mp (.tail _ (.tail _ v)) ?_)
    · exact (composeUpto A B C y x y (.tail _ ab) (.tail _ a) (.tail _ b)
        (.hyp (.head _)) (.arith fun _ _ => Nat.le_refl _)).mono (by decide)
    · exact composeUpto W A V y y x (.tail _ (.tail _ wa)) (.head _)
        (.tail _ (.tail _ a)) (.arith fun _ _ => Nat.le_refl _) (.hyp (.tail _ (.head _)))

theorem joinRaces (A B C U V W : Form (n::g)) (j : VN g) (l : 1 ≤ M)
    (ab : links A B C ∈ Γ) (bw : links B W U ∈ Γ) (wa : links W A V ∈ Γ)
    (a : race A U j ∈ Γ) (b : race B V j ∈ Γ) :
    RPrv M P 26 Γ (race C W j) := by
  have b' := more_mem n b
  unfold Form.up at b'
  rw [raceRen] at b'
  refine raceE A U j a ?_
  refine raceE (push B) (push V) (.s j) (.tail _ (.tail _ b')) ?_
  unfold Form.up
  rw [raceRen,raceRen]
  refine joinMarks (push (push A)) (push (push B)) _ (push (push U)) (push (push V)) _
    _ (.s .z) .z l ?_ ?_ ?_ ?_ ?_ (.head _) (.tail _ (.head _))
  · exact .tail _ (.tail _ (more_mem n (.tail _ (.tail _ (more_mem n ab)))))
  · exact .tail _ (.tail _ (more_mem n (.tail _ (.tail _ (more_mem n bw)))))
  · exact .tail _ (.tail _ (more_mem n (.tail _ (.tail _ (more_mem n wa)))))
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem sharedMarks (A B : Form (n::g)) (j x y : VN g) (l : 1 ≤ M)
    (a : upto A x ∈ Γ) (u : (upto B x).imp (leN j x) ∈ Γ)
    (b : upto B y ∈ Γ) (v : (upto A y).imp (leN j y) ∈ Γ) :
    RPrv M P 12 Γ (upto A j) := by
  refine numCases (fun r => r x ≤ r y) (fun r => r y ≤ r x)
    (fun _ => Nat.le_total _ _) l ?_ ?_
  · refine RPrv.impE (.tail _ u) ?_ ?_
    · exact (shorten B x y (.tail _ b) (.head _)).mono (by decide)
    · exact (shorten A j x (.tail _ (.tail _ a)) (.head _)).mono (by decide)
  · refine RPrv.impE (.tail _ v) ?_ ?_
    · exact (shorten A y x (.tail _ a) (.head _)).mono (by decide)
    · refine RPrv.have' (leN j x) (Nat.zero_le _) ?_ ?_
      · exact .arith fun _ r => Nat.le_trans (r _ (.head _)) (r _ (.tail _ (.head _)))
      · exact shorten A j x (.tail _ (.tail _ (.tail _ a))) (.head _)

theorem shared (A B : Form (n::g)) (j : VN g) (l : 1 ≤ M)
    (a : race A B j ∈ Γ) (b : race B A j ∈ Γ) :
    RPrv M P 16 Γ (upto A j) := by
  have b' := more_mem n b
  unfold Form.up at b'
  rw [raceRen] at b'
  refine raceE A B j a ?_
  refine raceE (push B) (push A) (.s j) (.tail _ (.tail _ b')) ?_
  exact sharedMarks (push (push A)) (push (push B)) (.s (.s j)) (.s .z) .z l
    (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.tail _ (.head _))

#print axioms joinRaces
#print axioms shared
end FiniteTypes.Ordered
