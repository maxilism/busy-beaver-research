-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Bill397
import Back397
import Align397
/- Compare a scheduled run with a reverse run at a larger radix. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {a O n h k y Y : Nat} {T : Tab}

/-- Mutual induction on the old derivation. The physical run is arbitrary:
    its invoke constructors supply the local laws and the power payment. -/
theorem covers (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (r : Schedule.RunG a h T n y)
    (f : Fuel a n) (b : Ghost.Bound a n T) (l : h < a) : Covers a O h T n y := by
  have pos : 2 ≤ O := by omega
  induction r using Schedule.RunG.rec (motive_2 := fun k T n A m y _ =>
    Fuel a n → Ghost.Bound a n T → k+1<a → (∀ t ∈ A, t ∈ T) →
    Fuel a m → n^n ≤ m → Bill a O k T n A m y) with
  | zero =>
    intro N U R Y _ e r
    exact Nat.le_trans e (progress pos r (by omega))
  | @next k T n m y sweep _ ih ig =>
    intro N U R Y p e r
    have low : k<a := by omega
    have hn := f.two ha
    have f' : Fuel a (n^n) := f.raise ha (by omega)
    obtain ⟨g,gm⟩ := Sched.advance ha sweep f f'
    have nm : n ≤ m := Nat.le_trans (pow_ge hn (by omega)) g
    cases r with
    | @next _ _ _ M _ s z =>
      obtain ⟨V,X,pick,ex,sx⟩ := opening p ha low hn e s
      have gt := ih f b l (fun _ i => i) f' (Nat.le_refl _) p pick (by omega) ex sx
      obtain ⟨P,W,E,Z,mp,q,w,zy⟩ := regrow ha ho (by omega) low (p.up nm) z
      exact Nat.le_trans (ig gm ((b.relax nm).grow k) low q (by omega) w) zy
  | done =>
    rename_i f _ _ _ _ _
    have hn := f.two ha
    intro N H U V R M Y _ _ le e s
    exact Nat.le_trans e (advance pos s (by omega) (by omega))
  | @reject k T n m t A y _ _ ih =>
    rename_i f b low sub g p
    intro N H U V R M Y rep picks le e s
    have hn := f.two ha
    have hm := g.two ha
    have nm : n ≤ m := Nat.le_trans (pow_ge hn (by omega)) p
    obtain ⟨u,S,B,x,_,tail,px,r⟩ := selected picks (by omega) (by omega) s
    obtain ⟨X,c,w⟩ := charge r hn le (by omega)
    have cost := Nat.le_trans (powers hm hn (Nat.le_trans e px) (Nat.le_refl _)) c
    exact ih f b low (fun _ j => sub _ (.tail _ j)) (g.raise ha (by omega))
      (Nat.le_trans p (pow_ge hm (by omega))) rep tail le cost w
  | @invoke k T n m t A z y eq child _ ir ih =>
    rename_i f b low sub g p
    intro N H U V R M Y rep picks le e s
    have hn := f.two ha
    have lk : k<a := by omega
    have mem := sub _ (.head _)
    obtain ⟨u,S,B,x,link,tail,px,r⟩ := selected picks (by omega) (by omega) s
    have ok := link.gate rep.1 lk eq
    cases r with
    | reject h => exact (disjoint (t:=u) pos ok h).elim
    | invoke _ law _ call last =>
      have hu : 0 < u.k := by have w := link.eq; unfold lev at w; omega
      obtain ⟨D,entry⟩ := link.back rep.1 law ha ho lk f ⟨ha,f,b,mem,lk⟩ rep.2.2
      obtain ⟨P,W,E,Z,xp,q,w,zy⟩ := spend ha ho (by omega) link.i hu (entry.up p) call
      have paid := ir g ((b.restore ha f mem (.mk k [] id)).relax p) link.i q (by omega) w
      obtain ⟨u,gz⟩ := Schedule.progress ha child g
      exact ih f b low (fun _ j => sub _ (.tail _ j)) gz (Nat.le_trans p u) rep tail le
        (Nat.le_trans paid zy) last

private theorem firstOld (ak : k+1=a) (r : Schedule.RunG a a [] a y) :
    Schedule.RunG a k (put k []) (a^a) y := by
  rw [←ak] at r ⊢
  cases r with | next s u => cases s; exact u

/-- The root sweep is empty in Schedule. The first unselected job at
    cursor a pays for a^a, so the old bounds are needed only from then on. -/
theorem cross (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (r : RunG O O [] O Y) :
    2*Schedule.V a+2 ≤ Y := by
  let k := a-1
  have ak : k+1 = a := by unfold k; omega
  have low : k < a := by omega
  have old := firstOld ak (Schedule.spec ha).2.2
  have f := Fuel.first ha
  have after := covers ha ho old f ((Ghost.emptyBound ha f).grow _) low
  obtain ⟨N,hN,w⟩ := start ha ho r
  obtain ⟨R,d⟩ := Book.start ha O
  have p : Rep a O (a^a) (k+1) R [] (anchors O a) := by
    rw [ak]; exact ⟨d,⟨[],(List.append_nil _).symm⟩,.nil⟩
  cases w with
  | @next _ _ _ M _ s z =>
    obtain ⟨V,X,_,ex,sx⟩ := opening p ha low ha (Nat.le_trans ho hN) s
    have mx := advance (by omega) sx (by omega) (by omega)
    obtain ⟨P,W,E,Z,mp,q,v,zy⟩ := regrow ha ho (by omega) low p z
    exact Nat.le_trans (after q (by omega) v) zy

#print axioms covers
#print axioms cross
end BBZ.DOne.Rev
