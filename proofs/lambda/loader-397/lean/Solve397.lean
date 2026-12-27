-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Heads397
import Move397
import Cold397
/- Existence of a terminating run at each radix of at least two. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {o n k m : Nat} {T A : Tab} {t : Row} {z : Node}

/-- Relax only the top-level use bound. A rejecting head restores the
    counter budget before the remaining gates, which may still accept. -/
def Ready (o n : Nat) (T : Tab) := Bound o n T ∨
  (Bound o (n^2) T ∧ (∀ t ∈ T, Bound o n t.src) ∧ Begins (Blocked o) T)

theorem Ready.weak (a : Ready o n T) (h : 2 ≤ n) : Bound o (n^2) T := by
  rcases a with b|b
  · exact b.relax (pow_ge h (by omega))
  · exact b.1

theorem Ready.src (a : Ready o n T) : ∀ t ∈ T, Bound o n t.src := by
  rcases a with b|b
  · exact fun _ e => b.sub e
  · exact b.2.1

theorem Ready.warm (a : Ready o n (t::A)) (h : ¬Blocked o t) : Bound o n (t::A) := by
  rcases a with b|b
  · exact b
  · exact (h b.2.2.first).elim

private theorem budget (ho : 2 ≤ o) (f : Fuel o n) : n * n^2 ≤ n^n := by
  have nn : 2^2 ≤ n := Nat.le_trans (Nat.pow_le_pow_left ho 2)
    (Nat.le_trans (Nat.pow_le_pow_right (show 0 < o by omega) ho) f.large)
  rw [Nat.mul_comm, ←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Validity is required only at a positive height: growth to zero
    introduces an untestable continuation with unit label. -/
def Total (o : Nat) (z : Node) := z.ht ≤ o → ∀ {n}, Fuel o n → Heads z.tab →
  (0 < z.ht → Valid o z.tab) → Ready o n z.tab →
  ∃ y, n ≤ y ∧ (0 < z.ht → n^n ≤ y) ∧ Fuel o y ∧ RunG o z.ht z.tab n y

/-- After the first job we can afford a cubic bound on the restored
    table, even if entry was relaxed and the multiplier remains `n`. -/
private theorem tail (ho : 2 ≤ o) (f : Fuel o n) (w : Heads T) (v : Valid o T)
    (a : Ready o n T) (ih : ∀ u, Ghost.Child o u ⟨k+1,T⟩ → Total o u) (g : Fuel o m)
    (b : n^n ≤ m) (e : ∀ t ∈ A, t ∈ T) :
    ∃ y, m ≤ y ∧ Fuel o y ∧ SweepG o k T n A m y := by
  have hn := f.two ho
  have wa := a.weak hn
  induction A generalizing m with
  | nil => exact ⟨_,Nat.le_refl _,g,.done⟩
  | cons t A next =>
    have p := e t (.head _)
    have sub := fun u (h : u ∈ A) => e u (.tail _ h)
    rcases wa.gate ho p with ok|r
    · obtain ⟨laws,split,bd,_,valid⟩ := back397 ho f (pow_ge hn (by omega)) wa a.src v p
      have edge : Ghost.Child o ⟨t.k,ret o n T t⟩ ⟨k+1,T⟩ := .ret p (lev_lt ho _) ok split
      obtain ⟨x,l,big,q,h⟩ := ih _ edge (Nat.le_of_lt laws.lt) g (w.ret p o n) (fun _ => valid)
        (.inl (bd.relax (Nat.le_trans (budget ho f) b)))
      obtain ⟨y,c,d,s⟩ := next q (Nat.le_trans b l) sub
      exact ⟨y,Nat.le_trans l c,d,.invoke ok laws (big (v.pos p)) h s⟩
    · have u := pow_ge (g.two ho) (show 1 ≤ n by omega)
      obtain ⟨y,l,q,s⟩ := next (g.raise ho (by omega)) (Nat.le_trans b u) sub
      exact ⟨y,Nat.le_trans u l,q,.reject r s⟩

private theorem sweep (ho : 2 ≤ o) (f : Fuel o n) (w : Heads T) (v : Valid o T)
    (a : Ready o n T) (ih : ∀ u, Ghost.Child o u ⟨k+1,T⟩ → Total o u) :
    ∃ m, n^n ≤ m ∧ Fuel o m ∧ SweepG o k T n T n m := by
  have hn := f.two ho
  cases T with
  | nil => cases w.front
  | cons t A =>
    have p : t ∈ t::A := .head _
    have sub : ∀ u ∈ A, u ∈ t::A := fun _ e => .tail _ e
    by_cases r : Blocked o t
    · obtain ⟨m,b,g,s⟩ := tail ho f w v a ih (f.raise ho (m:=n) (by omega)) (Nat.le_refl _) sub
      exact ⟨m,b,g,.reject r s⟩
    have b := a.warm r
    have ok := (b.gate ho p).resolve_right r
    obtain ⟨laws,split,bd,src,valid⟩ := back397 ho f (Nat.le_refl _) b a.src v p
    have edge : Ghost.Child o ⟨t.k,ret o n (t::A) t⟩ ⟨k+1,t::A⟩ := .ret p (lev_lt ho _) ok split
    have ready : Ready o n (ret o n (t::A) t) :=
      .inr ⟨by rw [Nat.pow_two]; exact bd,src,coldHead hn ok w.front.first⟩
    obtain ⟨x,_,big,g,h⟩ := ih _ edge (Nat.le_of_lt laws.lt) f (w.ret p o n) (fun _ => valid) ready
    have bx := big (v.pos p)
    obtain ⟨m,u,q,s⟩ := tail ho f w v a ih g bx sub
    exact ⟨m,Nat.le_trans bx u,q,.invoke ok laws bx h s⟩

/-- Structural induction on accessibility. -/
theorem solve (ho : 2 ≤ o) (g : Ghost.Good o z) : Total o z := by
  induction g with
  | intro z _ ih =>
    rcases z with ⟨(_|k),T⟩
    · intro _ n f _ _ _
      exact ⟨_,pow_ge (f.two ho) (by omega),fun p => (Nat.lt_irrefl 0 p).elim,
        f.raise ho (by omega),.zero⟩
    intro hz n f w v a
    have hk : k+1 ≤ o := hz
    have valid := v (Nat.zero_lt_succ _)
    obtain ⟨m,b,u,s⟩ := sweep ho f w valid a ih
    have hn := f.two ho
    have l := Nat.le_trans (pow_ge hn (show 1 ≤ n by omega)) b
    have warm : Bound o m T := (a.weak hn).relax
      (Nat.le_trans (Nat.pow_le_pow_right (by omega) hn) b)
    obtain ⟨y,e,_,q,r⟩ := ih _ .grow (show k ≤ o by omega) u (w.grow k)
      (fun p => valid.grow p hk) (.inl (warm.grow k))
    exact ⟨_,Nat.le_trans l e,fun _ => Nat.le_trans b e,q,.next s r⟩

/-- Explicit empty-root growth, one identity invocation and its shifted
    rejection. Both following growth calls are warm, even when k = 0. -/
private theorem start (ho : 2 ≤ o) (hk : (k+1)+1 = o) :
    ∃ y, o^o ≤ y ∧ RunG o ((k+1)+1) [] o y := by
  let t := Row.mk (k+1) [] id
  let T := [t]
  let U := ret o o T t
  have p : t ∈ T := .head _
  have ht : Heads T := Heads.start (k+1)
  have vt : Valid o T := (Valid.empty o).grow (k:=k+1) (by omega) (by omega)
  have gt : Ghost.Good o ⟨k+1,T⟩ :=
    (Ghost.root_good o ((k+1)+1)).inv (.grow (T:=[]) (h:=k+1))
  obtain ⟨laws,split,bu,vu⟩ := cold397 ho hk
  have gu : Ghost.Good o ⟨k+1,U⟩ := gt.inv (.ret p (lev_lt ho _) rfl split)
  have rej : SweepG o k U o U o (o^o) :=
    .reject (head_blocks (t:=t) (o:=o) ho rfl rfl) .done
  obtain ⟨x,l,_,f,c⟩ := solve ho (gu.inv .grow) (show k ≤ o by omega) (Fuel.first ho)
    ((ht.ret p o o).grow k) (fun pos => vu.grow pos (by omega)) (.inl (bu.grow k))
  have sw : SweepG o k T o T o x := .invoke (t:=t) rfl laws l (.next rej c) .done
  have bt : Bound o x T := ((Bound.empty ho).grow (k+1)).relax l
  obtain ⟨y,b,_,_,r⟩ := solve ho (gt.inv .grow) (show k ≤ o by omega) f
    (ht.grow k) (fun pos => vt.grow pos (by omega)) (.inl (bt.grow k))
  exact ⟨y,Nat.le_trans l b,.next .done (.next sw r)⟩

/-- Every radix at least two admits a full reverse round. -/
theorem round (ho : 2 ≤ o) : ∃ y, o^o ≤ y ∧ RunG o o [] o y := by
  cases o with
  | zero => contradiction
  | succ o =>
    cases o with
    | zero => contradiction
    | succ k => exact start ho (k:=k) rfl

#print axioms solve
#print axioms round
end BBZ.DOne.Rev
