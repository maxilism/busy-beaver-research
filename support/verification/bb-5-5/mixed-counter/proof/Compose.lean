/- From individual raw tape rewrites to the exact terminal pair. -/
import Growth
import Raw
namespace BB55Compose
open Raw Raw.M Raw.S Raw.Q BB55Growth
abbrev Goes (c d : Cfg) := ∃ t : Nat, run U t c = d
theorem skip (c : Cfg) : Goes c c := ⟨0,rfl⟩
theorem seq {a b c : Cfg} (h : Goes a b) (g : Goes b c) : Goes a c := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := g; exact ⟨i+j,cat _ hi hj⟩

def check (p : Side) : Cfg := ⟨Q.B,p,s0,blank⟩
def D (r n : Nat) (p : Side) := check (rep s1 n (rep s2 r p))
def normal (p : Side) (b : St) := D (b.1+2) b.2 (s0 <: p)
def reset (p : Side) := D 2 1 (s1 <: s1 <: s0 <: p)
def fin (p : St) : Cfg := ⟨Z,s1 <: blank,s3,
  rep s3 (if p.1 = 0 then 1 else 0) (rep s2 (p.2+(p.1+2)+2) blank)⟩

/-- The `rules` fields are proved for `Raw.canonicalTable U` in the linking module.
    No clock bound on a primitive evaluation is needed for the U proof. -/
structure Rules where
  one1 : ∀ n p, Goes (D 1 n (s1 <: p)) (D 1 (n+2) p)
  oneS : ∀ k n p, Goes (D (k+2) n (s1 <: p)) (D (k+1) 1 (rep s1 (n+2) (s2 <: p)))
  two : ∀ k n p, Goes (normal (s2 <: p) (k,n))
    (D (n+k+3) 1 (rep s1 (if k=0 then 2 else 1) (s0 <: p)))
  three : ∀ k n p, Goes (normal (s3 <: p) (k,n)) (reset (rep s2 (n+k+3) p))
  four : ∀ k n p, Goes (normal (s4 <: p) (k,n))
    (D 1 1 (s1 <: s0 <: rep s3 (n+k+3) p))
  rank1Three : ∀ n p, Goes (D 1 n (s0 <: s3 <: p)) (reset (rep s2 (n+1) p))
  halt : ∀ b, Goes (normal blank b) (fin b)

/-- Evaluate any consecutive run of equal tokens against an arbitrary prefix. -/
private theorem evalBlock {β : Type} (q : Side → β → Cfg) (g : β → β) (x : S)
    (next : ∀ p b, Goes (q (x <: p) b) (q p (g b))) (m : Nat) (p : Side) (b : β) :
    Goes (q (rep x m p) b) (q p (it g m b)) := by
  induction m generalizing b with
  | zero => exact skip _
  | succ m ih => exact seq (next _ _) (it_head g m b ▸ ih (g b))

private theorem eval1 (H : Rules) (k n : Nat) (p : Side) :
    Goes (D (k+1) n (s1 <: p)) (D (k+1) (BB55Growth.F k n) p) := by
  induction k generalizing n p with
  | zero => exact H.one1 _ _
  | succ k ih =>
    have h := evalBlock (fun p n => D (k+1) n p) (BB55Growth.F k) s1
      (fun p n => ih n p) (n+2) (s2 <: p) 1
    unfold D at h ⊢
    rw [rep_last s2 (k+1) p] at h
    exact seq (H.oneS k n p) h

theorem normReset (H : Rules) (p : Side) : Goes (reset p) (normal p seed) := by
  have h := evalBlock (fun p n => D 2 n p) (BB55Growth.F 1) s1
    (fun p n => eval1 H 1 n p) 2 (s0 <: p) 1
  exact h

theorem evalTwo (H : Rules) (p : Side) (b : St) :
    Goes (normal (s2 <: p) b) (normal p (T b)) := by
  obtain ⟨k,n⟩ := b
  apply seq (H.two k n p)
  have h := evalBlock (fun p n' => D (n+k+3) n' p) (BB55Growth.F (n+k+2)) s1
    (fun p n' => eval1 H (n+k+2) n' p) (if k=0 then 2 else 1) (s0 <: p) 1
  by_cases hk : k = 0
  · simp only [hk, ite_eq_left] at h; simp only [hk,T,val,ite_eq_left]; exact h
  · simp only [hk, ite_false] at h; simp only [T,val,hk,ite_false]; exact h

theorem fromReset (H : Rules) (m : Nat) (p : Side) :
    Goes (reset (rep s2 m p)) (normal p (block m)) :=
  seq (normReset H _) (evalBlock normal T s2 (evalTwo H) _ _ _)

theorem evalThree (H : Rules) (p : Side) (b : St) :
    Goes (normal (s3 <: p) b) (normal p (V b)) :=
  seq (H.three b.1 b.2 p) (fromReset H _ _)

def bootEnd := reset (rep s2 4 (s3 <: s2 <: s4 <: blank))

private theorem finishKick (H : Rules) (k n : Nat) :
    Goes (normal (s4 <: blank) (k,n)) (fin (it V (n+k+2) (block 4))) := by
  have h4 := H.four k n blank
  have h5 := H.one1 1 (s0 <: rep s3 (n+k+3) blank)
  have h6 := H.rank1Three 3 (rep s3 (n+k+2) blank)
  have h7 := fromReset H 4 (rep s3 (n+k+2) blank)
  have h8 := evalBlock normal V s3 (evalThree H) (n+k+2) blank (block 4)
  exact seq h4 (seq h5 (seq h6 (seq h7 (seq h8 (H.halt _)))))

private theorem fp_unfold : finalPair = it BB55Growth.V ordinaryCount (block 4) := rfl
private theorem pk_unfold : preKick = T (BB55Growth.V (block 4)) := rfl
private theorem boot_unfold : bootEnd = reset (rep s2 4 (s3 <: s2 <: s4 <: blank)) := rfl

theorem afterBoot (H : Rules) : Goes bootEnd (fin finalPair) := by
  have h1 := fromReset H 4 (s3 <: s2 <: s4 <: blank)
  have h2 := evalThree H (s2 <: s4 <: blank) (block 4)
  have h3 := evalTwo H (s4 <: blank) (V (block 4))
  have h4 (p : St) : Goes (normal (s4 <: blank) p) (fin (it V (countFrom p) (block 4))) := by
    obtain ⟨k,n⟩ := p; exact finishKick H k n
  have last := h4 (T (BB55Growth.V (block 4)))
  have all := seq (seq (seq h1 h2) h3) last
  rw [boot_unfold,fp_unfold, show ordinaryCount = countFrom preKick from rfl,pk_unfold]
  exact all
end BB55Compose
