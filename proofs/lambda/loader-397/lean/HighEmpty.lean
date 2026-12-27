-- maxilism | CC BY 4.0 for original contributions
import HighDomain

/- The empty graph uses no parameters. Its padding is provided by any
   letter in the alphabet. -/
set_option autoImplicit false
namespace FiniteTypes.Ordered.High
open Lev BBZ.Free
variable {g h : Ctx} {t : Lev} {M P : Nat} {Γ : Hyps g}

def inhabited (S : Form [t]) : Form g := .ex t (allowed S .z)

theorem inhabitedRen (S : Form [t]) (ρ : Ren g h) :
    (inhabited S).ren ρ = inhabited S := by
  simp only [inhabited,Form.ren,allowedRen]; rfl

theorem inhabitedSize (S : Form [t]) : sz (inhabited (g:=g) S) ≤ limit S + 1 := by
  simp only [inhabited,allowed,sz,sz_ren,limit]; omega

theorem emptyWord (S : Form [t]) (m : VN g) (w : limit S + 40 ≤ M)
    (z : zeroF m ∈ Γ) (a : inhabited S ∈ Γ) : RPrv M P 30 Γ (.ex (word t) (words S m)) := by
  let f : Form (cell t::g) := .ar fun _ => False
  have low : Low (typeSlot (cell t)) f :=
    ⟨[], .ar fun _ => False, nilR, Nat.zero_le _, rfl⟩
  have size : max (typeSlot (cell t)) (sz f) + 7 ≤ M := by
    simp only [f,sz,typeSlot]; unfold limit at w; omega
  refine RPrv.collectI f low size (RPrv.exHere ?_)
  apply RPrv.andI
  · apply RPrv.allI
    have h := more_mem n (more_mem (word t) a)
    unfold Form.up at h
    rw [inhabitedRen,inhabitedRen] at h
    refine RPrv.exE (a:=allowed S .z) (.tail _ h) (RPrv.exHere ?_)
    refine RPrv.andI (.hyp (.head _)) (RPrv.orL ?_)
    apply RPrv.arith
    intro v r
    have e : v (.s (.s (.s m))) = 0 :=
      r _ (.tail _ (more_mem t (.tail _ (more_mem n (more_mem (word t) z)))))
    change v (.s (.s (.s m))) ≤ v (.s .z)
    omega
  apply RPrv.andI
  · apply RPrv.allI
    apply RPrv.impI
    apply RPrv.arithF
    intro v r
    have e : v (.s (.s m)) = 0 := r _ (.tail _ (.tail _ (more_mem n (more_mem (word t) z))))
    have b : v .z < v (.s (.s m)) := r _ (.head _)
    omega
  · apply RPrv.allI
    apply RPrv.impI
    let b : Form (cell t::cell t::word t::g) := .ar fun _ => False
    refine RPrv.have' (b.atV .z) (by rw [sz_atV]; exact Nat.zero_le _) ?_ ?_
    · exact RPrv.setE (S:=.s .z) (a:=b) (.tail _ (.head _)) .z (.hyp (.head _))
    exact RPrv.arithF fun _ r => r _ (.head _)

#print axioms emptyWord
end FiniteTypes.Ordered.High
