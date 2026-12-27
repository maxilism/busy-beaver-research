-- maxilism | CC BY 4.0 for original contributions
import GInduct
import GExt
import GCollect
import Bound

/- Finite guarded translation of hzyhhzy's measured Tree, including
   the full numerical signature. A single closed family of guards must
   solve every listed template with the same family. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free
variable {g : Ctx} {K H P d : Nat} {Γ : Hyps g}

theorem transport (t : Tree K P d Γ) (l : g.length+2*d ≤ H) : Plan K H P d Γ := by
  induction t with
  | clash a i j =>
    refine .pure fun {_ _ _} _ _ {_} w => ?_
    exact (RTree.clash _ (w.get i) (w.get j)).taller (Nat.zero_le _)
  | arithmetic h =>
    refine .pure fun {_ _ _} _ _ {_} w => ?_
    refine RTree.taller (.arithmetic ?_) (Nat.zero_le _)
    intro v p q
    exact h v (fun a i => p a (w.get i)) (fun a i => q a (w.get i))
  | ext x y u f i j k =>
    refine .pure fun {_ _ _} F _ {_} w => ?_
    exact (ext F (w.haveAll (by omega)) x y u f (w.get i) (w.get j) (w.get k)).taller
      (Nat.le_trans (by omega) costBase)
  | thin b j _ ih =>
    refine (ih (by omega)).one b fun {_ _ _} _ _ p {_} w => ?_
    exact (p ⟨fun m => w.get (j _ m),w.haveAll⟩).taller (costMono b)
  | cut a f _ _ ih jh =>
    refine (ih (by omega)).two (jh (by omega)) fun {_ _ _} F _ p q {_} w => ?_
    exact grow (.cut _ (F.fitRel f) (p (w.cons a)) (q (w.cons a.neg)))
  | dn f i _ ih =>
    refine (ih (by omega)).one (Nat.le_succ _) fun {_ _ _} F _ p {_} w => ?_
    exact grow (.dn (F.fitRel f) (w.get i) (p (w.cons _)))
  | pair i _ ih =>
    refine (ih (by omega)).one (Nat.le_succ _) fun {_ _ _} _ _ p {_} w => ?_
    exact grow (.pair (w.get i) (p ((w.cons _).cons _)))
  | branch f f' i _ _ ih jh =>
    refine (ih (by omega)).two (jh (by omega)) fun {_ _ _} F _ p q {_} w => ?_
    exact grow (.branch (F.fitRel f) (F.fitRel f') (w.get i) (p (w.cons _)) (q (w.cons _)))
  | fresh i _ ih =>
    refine (ih (by simp only [List.length_cons]; omega)).one (Nat.le_succ _) fun {_ _ _} _ _ p {_} w => ?_
    exact (w.fresh i p).taller (by rw [costSucc]; omega)
  | useAt x f i _ ih =>
    refine (ih (by omega)).one (Nat.le_succ _) fun {_ _ _} F _ p {_} w => ?_
    exact (F.useAt w x f i p).taller (by rw [costSucc]; omega)
  | @nonempty g Γ d k _ ih =>
    refine (ih (by simp only [List.length_cons]; omega)).one (Nat.le_succ _) fun {_ _ e} F _ p {_} w => ?_
    exact (F.nonempty w k p).taller (by have := costBase (H:=H) (d:=d) (e:=e); rw [costSucc]; omega)
  | number b a f t _ ih =>
    refine (ih (by simp only [List.length_cons]; omega)).one (Nat.le_succ _) fun {_ _ _} _ _ p {_} w => ?_
    exact grow (.number b a f t (p (w.num.cons (.ar a))))
  | replace a x y i j _ ih =>
    refine (ih (by omega)).one (Nat.le_succ _) fun {A _ _} _ _ p {_} w => ?_
    have h := w.get j
    have r := p (w.cons (a.atV y))
    rw [← relAt] at h r
    exact grow (.replace (rel A a) x y (w.get i) h r)
  | zero _ ih =>
    refine (ih (by simp only [List.length_cons]; omega)).one (Nat.le_succ _) fun {_ _ _} _ _ p {_} w => ?_
    exact grow (.zero (p (w.num.cons _)))
  | succ x _ ih =>
    refine (ih (by simp only [List.length_cons]; omega)).one (Nat.le_succ _) fun {_ _ _} _ _ p {_} w => ?_
    exact grow (.succ x (p (w.num.cons _)))
  | pred x _ ih =>
    refine (ih (by simp only [List.length_cons]; omega)).one (Nat.le_succ _) fun {_ _ _} _ _ p {_} w => ?_
    exact grow (.pred x (p (w.num.cons _)))
  | induction a x f i _ _ ih jh =>
    refine (ih (by simp only [List.length_cons]; omega)).two (jh (by simp only [List.length_cons]; omega)) ?_
    exact fun _ m p q => passInduct a x f i (by omega) m p q
  | @collect g k Γ d a _ s b z _ ih =>
    let t : Template K H := ⟨g,k,a,by omega,by omega,bodySize a s z⟩
    refine (ih (by simp only [List.length_cons]; omega)).request t fun {A M e} F _ u p {Δ} w => ?_
    have r := p ((w.pos k).cons (setDef a))
    have c : Covers A Δ := w.haveAll (by simp only [high] at b; omega)
    have x : RTree (wid M) P (cost H e d) (ok A .z :: rel A (setDef a) :: more (pwr k) Δ) := by
      refine r.thin (Nat.le_refl _) ?_
      intro y j; simp only [List.mem_cons] at *; grind only
    exact (collect t F u c x).taller (by have := costBase (H:=H) (e:=e) (d:=d); rw [costSucc]; omega)

/-- Only one finite list is needed for each source proof. Nothing on
    the right asks for comprehension at arbitrary ambient parameters. -/
theorem boundPlan {R : Nat → Nat → Prop} (p : Tree K P d [(bound R).neg]) :
    ∃ L : List (Template K (2*d)), L.length ≤ 2^d ∧
      ∀ {A M e}, Frame A K M P e → (∀ i, sz (A i)+8*K+8*(2*d)+200 ≤ M) →
      (∀ t ∈ L, Solves A M P e t) → RTree (wid M) P (e+(40*d+400)*(d+1)) [(bound R).neg] := by
  obtain ⟨L,b,q⟩ := transport p (H:=2*d) (by simp)
  refine ⟨L,b,fun {A M e} F m u => ?_⟩
  rw [show e+(40*d+400)*(d+1) = cost (2*d) e d by unfold cost; rw [Nat.mul_left_comm 20 2 d]; congr 3; omega]
  refine q F m u ⟨?_,?_⟩
  · intro a i; obtain rfl := List.mem_singleton.mp i; exact .head _
  · intro _ _ x; nomatch x

#print axioms transport
#print axioms boundPlan
end FiniteTypes.Guard
