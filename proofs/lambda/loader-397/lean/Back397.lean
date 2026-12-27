-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Rows397
/- An invocation restores a saved projection, including its unused prefix. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver Sched Labels
open Contest (paste ren hg extend)
open Ghost.Bump (mul_bound)
variable {a O n N m k h i j x y z : Nat} {U V W T A : Tab} {u v t : Row}
  {R S E : Rel} {f g : Nat → Nat}

theorem Book.start (ha : 2 ≤ a) (O : Nat) : ∃ R, Book a O (a^a) R := by
  refine ⟨fun x y => ∃ i, i<a ∧ x=birth a i ∧ y=birth O (a+i),
    fun i l => ⟨i,l,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨i,l,rfl,rfl⟩
    exact ⟨birth_lt ha (Fuel.first ha) i,i,l,Tag.born (by unfold exp;omega)⟩
  · rintro x y z ⟨i,l,rfl,rfl⟩ ⟨j,h,e,rfl⟩
    have u := birth_ord ha l h; have v := birth_ord ha h l
    have : i=j := by omega
    rw [this]

/-- Extend the saved book S with the actual postimages of current R-labels on
    old fresh outputs. These new keys are beyond S and uniquely decodable. -/
theorem Book.extend (p : Book a O n R) (s : Book a O n S) (f : Nat → Nat) (ha : 2 ≤ a) (fuel : Fuel a n) :
    Book a O (n^n) (Contest.extend n R S f) := by
  have hn := fuel.two ha
  have ge {x y} (b : R x y) : n ≤ n*x := by
    obtain ⟨_,_,_,t⟩ := p.data b; exact Nat.le_mul_of_pos_right n (Ghost.Bump.pos ha t)
  refine ⟨fun k l => .inl (s.pure k l),?_,?_⟩
  · rintro x y (b|⟨i,j,h,rfl,rfl⟩)
    · exact (s.up (hg hn)).data b
    obtain ⟨l,k,g,t⟩ := p.data h; exact ⟨mul_bound hn l,k,g,fresh t fuel.res⟩
  · rintro x y z (b|⟨i,j,h,e,rfl⟩) (q|⟨k,l,w,u,rfl⟩)
    · exact s.fn b q
    · have := (s.data b).1; have := ge w; omega
    · have := (s.data q).1; have := ge h; omega
    · have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<n) (e.symm.trans u)
      cases eq; exact congrArg f (p.fn h w)

theorem Pair.gate (p : Pair a O n R S i t u) (r : Book a O n R) (l : i<a)
    (e : t.f (birth a i)=birth a i) : u.f (birth O (lev O u.k))=birth O (lev O u.k) := by
  rw [p.eq]
  have g := p.map _ _ (p.d.pure i l); rw [e] at g; exact r.fn g (r.pure i l)

/-- Only the old move needs a validity invariant. Its lower probe witness
    selects a saved sibling, so the physical invocation's undo law applies. -/
theorem Pair.shifts (p : Pair a O n R S i t u) (r : Book a O n R)
    (w : Laws O N u) (ha : 2 ≤ a) (ho : 2*a+2 ≤ O) (l : i < a)
    (mv' : Move a n T t i) (e : R x y) :
    extend n R S (ren O N (sh O u) (lev O u.k)) (ren a n t i x)
      (ren O N (sh O u) (lev O u.k) y) := by
  obtain ⟨_,k,lk,tk⟩ := r.data e
  unfold ren
  rcases rename_spec a n t (birth a i) x with ⟨_,eq⟩|⟨s,hs,h,eq⟩
  · rw [eq]; split
    · rename_i lt
      obtain ⟨gt,hk⟩ := (Ghost.Bump.before ha tk lk l).mp lt
      have up : lev O u.k < a+k := by rw [p.eq]; omega
      subst x; rw [r.fn e (r.pure k lk),w.higher up (by omega)]
      exact .inl (p.d.pure _ lk)
    · exact .inr ⟨_,_,e,rfl,rfl⟩
  · obtain ⟨v,j,le,z⟩ := p.r.tag hs
    have test := (mv'.iff_hit tk hs).mp h
    have w' := p.map _ _ z; rw [test.1] at w'
    have lower : lev O v.k < lev O u.k := by rw [p.eq,le]; exact Nat.add_lt_add_left test.2 _
    rw [eq,r.fn e w',w.undo j lower]
    exact .inl z

theorem Pair.back (p : Pair a O n R S i t u) (r : Book a O n R) (w : Laws O N u)
    (ha : 2≤a) (ho : 2*a+2≤O) (l : i<a) (f : Fuel a n) (mv' : Move a n T t i)
    (rows : Rows a O n R T U) :
    ∃ E, Rep a O (n^n) (t.k+1) E (paste a n T t i) (ret O N U u) := by
  refine ⟨_,r.extend p.d (ren O N (sh O u) (lev O u.k)) ha f,p.pre.right _,?_⟩
  have cp := rows.shift (fun _ _ h => p.shifts r w ha ho l mv' h)
  exact ((p.r.weak (fun _ _ h => .inl h)).append cp).up (hg (f.two ha))

#print axioms Pair.back
#print axioms Pair.gate
#print axioms Book.start
end BBZ.DOne.Rev
