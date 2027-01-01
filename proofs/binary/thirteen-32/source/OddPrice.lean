-- maxilism | CC BY 4.0
import ThirteenFirst
import TowerBoth
import GatePowers

namespace OddPrice
open TLM TLM.Mirror TLM.Guard TLM.Link.Triad TLM.Link.Tower
open BEntry F17.Gate
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem first {v : Mirror.Word} {f : List E} {m : Nat}
    (d : Drains v f m) (hz : ∃ b l, f=E.Z b::l)
    (ok : Legal v) (whole : Legal (Adjacent.left v))
    {e : List E} (r : Run 0 (Adjacent.left v) e []) :
    2^(f.length-2) ≤ zeros e := by
  induction d generalizing e with
  | done => simp at hz
  | @more w v a b n s tail ih =>
    have ok' := s.legal ok
    cases s with
    | cut p t lo ev =>
      have cut : Step (Adjacent.left (p++t++[Int.ofNat (p.length+1)])) []
          (Adjacent.left (p++t++t.map (raise p.length t.length))) := upCut [-1] p t lo ev
      exact ih hz ok' (cut.legal whole) (positive r cut)
    | odd => simp at hz
    | zero =>
      have cut := upZero (p:=[]) (a:= -1) ok (by decide)
      have r' := positive r cut
      have legal := cut.legal whole
      have sz : v≠[] := by
        intro eq
        subst v
        have h := ok [] 0 [] rfl
        simp at h
      obtain ⟨_,_,bound⟩ := credit tail.run ok' sz (by simp [block]) r' legal
      simpa only [List.singleton_append,List.length_cons,Nat.add_sub_add_right] using
        (Nat.le_trans (Nat.le_add_right _ _) bound)

theorem next {h m n : Nat} {f e : List E} (lo : 2≤h) (ev : h%2=0)
    (d : Drains (stair h) f m) (r : Drains (stair (h+1)) e n) :
    2^(f.length-2) ≤ e.length := by
  have g := r.run
  have s := Link.Rail.legalStair (h+1)
  rw [← Adjacent.leftStair] at g s
  have pay := first d (Outer.first d lo ev) (Link.Rail.legalStair h) s g
  have bound (w : List E) : zeros w ≤ w.length := by
    induction w with
    | nil => exact Nat.le_refl 0
    | cons a w ih => cases a <;> simp only [zeros, List.length_cons] <;> omega
  exact Nat.le_trans pay (bound e)

theorem tall {e : List E} {m : Nat} (d : Drains (stair 10) e m) :
    2^56 ≤ e.length := by
  obtain ⟨f,r⟩ := (Link.Rail.legalStair 8).drain
  obtain ⟨_,q⟩ := r.drains
  have a := BEntry.Fork.below (by decide) q
  have := BEntry.Fork.heightPair q d
  have := BEntry.Fork.fullLast q (by decide)
  have : 2^56 ≤ 2^f.length := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms next
#print axioms tall
end OddPrice
