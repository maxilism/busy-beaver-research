-- maxilism | CC BY 4.0 for original contributions
import Bridge

/- Balanced cuts in the restricted hierarchy proof.
   Individual numerical steps adapted from KHier. -/
set_option autoImplicit false
namespace BBZ.DOne
open FiniteTypes FiniteTypes.Lev

theorem tot_zero : RDer 4 4 [(bound (graph (fgh 0))).neg] := by
  refine (RDer.dn (d:=3) (a:=.ex n (.neg (.ex n (.ar fun v => graph (fgh 0) (v (.s .z)) (v .z)))))
    fit (.head _) ?_)
  refine .fresh (.head _) ?_
  refine .succ (d:=1) .z ?_
  refine .useAt (d:=0) (a:=.ar fun v => graph (fgh 0) (v (.s (.s .z))) (v .z)) .z fit (.tail _ (.head _)) ?_
  refine .arithmetic ?_
  intro v a no
  exact no (fun v => graph (fgh 0) (v (.s .z)) (v .z)) (.head _) (a (fun v => v .z = v (.s .z)+1) (.tail _ (.head _)))

/-- One level of the hierarchy: one induction, weight 11 whatever f is. -/
theorem tot_step (f : Nat → Nat) :
    RDer 4 11 [bound (graph f),(bound (graph fun x => rep f x x)).neg] := by
  refine (RDer.dn (d:=10) (a:=.ex n (.neg (.ex n (.ar fun v => graph (fun x => rep f x x) (v (.s .z)) (v .z)))))
    fit (.tail _ (.head _)) ?_)
  refine .fresh (.head _) ?_
  refine RDer.induction (d:=1) (d':=3)
    (.ex n (.ar fun v => v .z = rep f (v (.s .z)) (v (.s (.s .z))))) .z (.here _ (by decide)) fit (.head _) ?_ ?_
  · refine .useAt (d:=0) (a:=.ar fun v => v .z = rep f (v (.s .z)) (v (.s (.s .z)))) (.s .z)
      fit (.tail _ (.head _)) ?_
    refine .arithmetic ?_
    intro v a no
    have k0 : v .z = 0 := a (fun v => v .z = 0) (.tail _ (.head _))
    refine no (fun v => v (.s .z) = rep f (v .z) (v (.s .z))) (.head _) ?_
    change v (.s .z) = rep f (v .z) (v (.s .z))
    rw [k0]; rfl
  · -- variables: k' = 0, k = 1, x = 2
    refine .fresh (a:=.ar fun v => v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s .z))))) (.tail _ (.head _)) ?_
    -- variables: y = 0, k' = 1, k = 2, x = 3
    refine .useAt (d:=2) (a:=.neg (.ex n (.ar fun v => graph f (v (.s .z)) (v .z)))) .z fit
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) ?_
    refine .dn (d:=1) (a:=.ex n (.ar fun v => graph f (v (.s .z)) (v .z))) fit (.head _) ?_
    refine .fresh (.head _) ?_
    -- variables: z = 0, y = 1, k' = 2, k = 3, x = 4
    refine .useAt (d:=0) (a:=.ar fun v => v .z = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s (.s .z)))))))
      .z fit ?_ ?_
    · exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    refine .arithmetic ?_
    intro v a no
    have hz : v .z = f (v (.s .z)) := a (fun v => graph f (v (.s .z)) (v .z)) (.tail _ (.head _))
    have hy : v (.s .z) = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s .z))))) :=
      a (fun v => v (.s .z) = rep f (v (.s (.s (.s .z)))) (v (.s (.s (.s (.s .z)))))) (by mem0)
    have hk : v (.s (.s .z)) = v (.s (.s (.s .z)))+1 :=
      a (fun v => v (.s (.s .z)) = v (.s (.s (.s .z)))+1) (by mem0)
    refine no (fun v => v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s (.s .z)))))) (.head _) ?_
    change v .z = rep f (v (.s (.s .z))) (v (.s (.s (.s (.s .z)))))
    rw [hk,hz,hy]; rfl

def claim (j : Nat) := bound (graph (fgh j))

/-- The range a..j contains at most 2^m one-step derivations. -/
theorem interval (m a j : Nat) (Γ : Hyps []) (h : a ≤ j) (w : j < a+2^m)
    (introA : 0 < a → claim (a-1) ∈ Γ) (last : (claim j).neg ∈ Γ) :
    RDer 4 (11+m) Γ := by
  induction m generalizing a j Γ with
  | zero =>
    rw [Nat.pow_zero] at w
    obtain rfl : a = j := by omega
    cases a with
    | zero =>
      refine tot_zero.thin (by decide) ?_
      intro b i
      obtain rfl := List.mem_singleton.mp i
      exact last
    | succ a =>
      refine (tot_step (fgh a)).thin (by decide) ?_
      intro b i
      rcases List.mem_cons.mp i with rfl | t
      · exact introA (by omega)
      · obtain rfl := List.mem_singleton.mp t
        exact last
  | succ m ih =>
    rw [Nat.pow_succ] at w
    by_cases t : j < a + 2^m
    · exact (ih a j Γ h t introA last).mono (by omega)
    have l : 0 < 2^m := Nat.two_pow_pos _
    let b := a + 2^m
    refine RDer.mono (RDer.cut (claim (b-1)) (d:=11+m) (d':=11+m) fit ?_ ?_) (by omega)
    · exact ih b j _ (by unfold b; omega) (by unfold b; omega) (fun _ => .head _) (.tail _ last)
    · exact ih a (b-1) _ (by unfold b; omega) (by unfold b; omega)
        (fun i => .tail _ (introA i)) (.head _)

theorem balanced (m j : Nat) (h : j < 2^m) : RDer 4 (11+m) [(claim j).neg] :=
  interval m 0 j _ (Nat.zero_le _) (by omega) (by omega) (.head _)

#print axioms balanced
end BBZ.DOne
