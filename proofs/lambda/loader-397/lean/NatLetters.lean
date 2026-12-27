-- maxilism | CC BY 4.0 for original contributions
import Coordinates

/- The base alphabet needs no well-order assumption. The projected predicate
   may quantify over high types. Only its free parameters must be numbers. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered
open Lev BBZ.Free
variable {g : Ctx} {M P d : Nat} {Γ : Hyps g}

def natOrder : Form (n::n::g) := leN (.s .z) .z

theorem natTrans : RPrv M P 10 Γ (transitive natOrder) := by
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.allI
  apply RPrv.impI
  apply RPrv.impI
  exact .arith fun _ r => Nat.le_trans (r _ (.tail _ (.head _))) (r _ (.head _))

def found (B : Form (n::g)) := Form.ex n (first B natOrder)

theorem before (B : Form (n::g)) (j : VN g) (w : sz B + 1 ≤ M)
    (a : upto B.neg j ∈ Γ) (h : (found B).neg ∈ Γ) : RPrv M P 13 Γ (B.atV j).neg := by
  apply RPrv.negI
  refine RPrv.negE (.tail _ h) (RPrv.exI (a:=first B natOrder) j ?_)
  have eq : (B.ren (keepArg n n)).ren (lift n (plug j)) = B := by
    rw [ren_ren]
    exact Form.ident _ _ (by intro i v; cases v <;> rfl)
  change RPrv _ _ _ ((B.atV j)::_) ((B.atV j).conj (.all n
    (((B.ren (keepArg n n)).ren (lift n (plug j))).imp (leN (.s j) .z))))
  rw [eq]
  refine RPrv.andI (.hyp (.head _)) (RPrv.allI (RPrv.impI ?_))
  refine numCases (fun v => v .z < v (.s j)) (fun v => v (.s j) ≤ v .z)
    (fun _ => Nat.lt_or_ge _ _) (by omega) ?_ (.hyp (.head _))
  refine RPrv.have' B.neg w ?_ (RPrv.negE (.head _) (.hyp (.tail _ (.tail _ (.head _)))))
  rw [← again B.neg]
  exact atIndex (push B.neg) .z (.s j)
    (.tail _ (.tail _ (more_mem n (.tail _ a)))) (.hyp (.head _))

theorem foundUp (B : Form (n::g)) : (found B).up n = found (push B) := by
  change Form.ex n ((first B natOrder).ren (lift n (wk n))) = _
  rw [firstRen]
  rfl

private theorem pushRen {h : Ctx} (B : Form (n::h)) (ρ : Ren h g) :
    (push B).ren (lift n (lift n ρ)) = push (B.ren (lift n ρ)) := by
  unfold push
  exact ren_two _ _ _ _ _ (by intro i v; cases v <;> rfl)

theorem noEarlierLow (B : Form (n::g)) (x : VN g) (lo : Low 3 B) (w : sz B+9 ≤ M)
    (h : (found B).neg ∈ Γ) : RPrv M P 16 Γ (upto B.neg x) := by
  let a := upto (push B).neg .z
  have szA : sz a + 1 ≤ M := by
    have h' := uptoSize (push B).neg .z
    simp only [push,sz,sz_ren] at h'
    unfold a push; omega
  have e : a.atV x = upto B.neg x := by
    have r : (push B).ren (lift n (plug x)) = B := by
      unfold push
      rw [ren_ren]
      exact Form.ident _ _ (by intro i v; cases v <;> rfl)
    simp only [a,Form.atV,upto,allRen,impRen,Form.ren,r]; rfl
  rw [← e]
  refine RPrv.induct a x ?_ szA ?_ ?_
  · rcases lo with ⟨k,C,ρ,l,rfl⟩
    refine ⟨k,upto (push C).neg .z,ρ,l,?_⟩
    simp only [a,upto,allRen,impRen,Form.ren,pushRen]
    rfl
  · apply uptoI
    apply RPrv.arithF
    intro v u
    have z : v (.s .z) = 0 := u _ (.tail _ (.head _))
    have b : v .z < v (.s .z) := u _ (.head _)
    omega
  · let D := push (push B)
    have r : a.ren (keepArg n n) = upto D.neg .z := by
      have f : (push B).ren (lift n (keepArg n n)) = D := by
        unfold D push
        apply ren_two
        intro i v
        cases v <;> rfl
      simp only [a,upto,allRen,impRen,Form.ren,f]; rfl
    rw [r]
    have l : sz D + 1 ≤ M := by simp only [D,push,sz_ren]; omega
    refine RPrv.have' (D.atV (.s .z)).neg (by rwa [sz,sz_atV]) ?_ ?_
    · have u := more_mem n (more_mem n h)
      change ((found B).up n |>.up n).neg ∈ _ at u
      rw [foundUp,foundUp] at u
      exact (before D (.s .z) l (.tail _ (.head _)) (.tail _ (.tail _ u))).mono (by decide)
    · refine RPrv.have' (leN (.s .z) (.s .z)) (Nat.zero_le _) (.arith fun _ _ => Nat.le_refl _) ?_
      exact (extendUpto D.neg (.s .z) (.s .z) .z (by omega)
        (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
        (.tail _ (.tail _ (.head _))) (.tail _ (.head _))).mono (by decide)

theorem noEarlier (B : Form (n::g)) (x : VN g) (lo : high g ≤ 3) (w : sz B+9 ≤ M)
    (h : (found B).neg ∈ Γ) : RPrv M P 16 Γ (upto B.neg x) :=
  noEarlierLow B x (.here _ lo) w h

theorem natLeastLow (B : Form (n::g)) (lo : Low 3 B) (w : sz B + 15 ≤ M) :
    RPrv M P 20 Γ (minimum B natOrder) := by
  apply RPrv.impI
  refine RPrv.exE (.head _) ?_
  change RPrv _ _ _ _ ((found B).up n)
  rw [foundUp]
  have s : sz (push B) + 9 ≤ M := by simp only [push,sz_ren]; omega
  have u : sz (upto (push B).neg .z) ≤ M := by
    have e := uptoSize (push B).neg .z
    simp only [sz] at e; omega
  refine RPrv.contra ?_ ?_
  · have l : Low 3 (push B) := by
      rcases lo with ⟨h,C,ρ,l,rfl⟩
      exact ⟨n::h,push C,lift n ρ,by simp [high,typeSlot,l],pushRen C ρ⟩
    refine RPrv.have' _ u (noEarlierLow (push B) .z l s (.head _)) ?_
    refine RPrv.have' B.neg (by rw [sz]; omega) ?_ (RPrv.negE (.head _)
      (.hyp (.tail _ (.tail _ (.tail _ (.head _))))))
    have a := before (M:=M) (P:=P) (push B) .z (by omega)
      (Γ:=(upto (push B).neg .z) :: (found (push B)).neg :: B ::
        more n (Form.ex n B::Γ)) (.head _) (.tail _ (.head _))
    unfold push at a
    rw [again] at a
    exact a.mono (by decide)
  · simp only [found,first,natOrder,leN,push,sz,sz_all,sz_imp,sz_ren,typeSlot]; omega

theorem natLeast (B : Form (n::g)) (lo : high g ≤ 3) (w : sz B + 15 ≤ M) :
    RPrv M P 20 Γ (minimum B natOrder) :=
  natLeastLow B (.here _ lo) w

theorem imageSize (u : Le n n) (x : VN g) (A : Form (word n::n::g))
    (C : Form (n::word n::n::n::g)) :
    sz (image u x A C natOrder) ≤ max 52 (max (sz A) (sz C)) + 29 := by
  let b := max 52 (max (sz A) (sz C))
  let D := indexed (byLetter C natOrder)
  let L := lex (shift A twice) (moved D twice) pos
  have d : sz D ≤ b + 8 := by
    have h := letterSize C natOrder
    rw [show sz (natOrder (g:=n::n::g)) = 0 from rfl,typeSlot] at h
    unfold D indexed b
    rw [sz_ren]; omega
  have k : sz L ≤ b + 20 := by
    refine Nat.le_trans (lexSize _ _ _) ?_
    simp only [shift,moved,sz_ren]
    unfold b at *; omega
  have f : sz (failures u x A) ≤ b + 10 := by
    have e := extendSize u (.s x : VN (n::g)) .z
    simp only [failures,bad,hasSet,sz,sz_setDef,cell,typeSlot] at e ⊢
    unfold b; omega
  have c : sz (contenders u x A D) ≤ b + 27 := by
    refine Nat.le_trans (firstBound (shift (failures u x A) twice) L) ?_
    simp only [typeSlot,cell,shift,sz_ren]
    unfold b at *; omega
  change sz (cutAt (contenders u x A D) (binary C slot)) ≤ b + 29
  simp only [cutAt,line,binary,sz,sz_ren,cell,typeSlot]
  unfold b at *; omega

theorem natAppend (u : Le n n) (x m : VN g) (A : Form (word n::n::g))
    (C : Form (n::word n::n::n::g)) (lo : high g ≤ 3)
    (w : max 52 (max (sz A) (sz C)) + 60 ≤ M)
    (sep : RPrv M P d (more n Γ) (separates A (indexed (byLetter C natOrder)) (.s m)))
    (cv : RPrv M P d (stage n Γ) (covered (shift A twice) (binary C slot))) :
    RPrv M P (max (d + 15) 150) Γ (.all n (total A (extend u (.s x) .z))) := by
  refine (coordinateAppend (d:=max d 20) u x m A C natOrder lo ?_
    (natTrans.mono (by omega)) (sep.mono (by omega)) (cv.mono (by omega)) ?_).mono ?_
  · simp only [natOrder,leN,sz,typeSlot]; omega
  · refine (natLeast (image u x A C natOrder) ?_ ?_).mono (by omega)
    · simp [high,typeSlot,lo]
    · have := imageSize u x A C; omega
  · simp only [typeSlot]; omega

#print axioms natLeast
#print axioms natAppend
end FiniteTypes.Ordered
