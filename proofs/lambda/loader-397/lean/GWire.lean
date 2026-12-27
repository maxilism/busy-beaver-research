-- maxilism | CC BY 4.0 for original contributions
import GData

/- Guards are needed on free variables only while the context fits
   the source width. In particular nonempty can introduce an unbounded
   sort. Raw logical rules continue to work there. -/
set_option autoImplicit false
namespace FiniteTypes.Guard
open Lev BBZ.Free
variable {g : Ctx} {k i : Lev} {K H M P d e : Nat} {Γ Δ : Hyps g} {A : Domain}

structure Wire (A : Domain) (K : Nat) (Γ Δ : Hyps g) : Prop where
  get : ∀ {a}, a ∈ Γ → rel A a ∈ Δ
  haveAll : high g < K → Covers A Δ

namespace Wire
variable {a b : Form g}

theorem cons (w : Wire A K Γ Δ) (a : Form g) : Wire A K (a::Γ) (rel A a::Δ) := by
  refine ⟨?_,fun e _ v => .tail _ (w.haveAll e v)⟩
  intro b h; rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  · exact .tail _ (w.get h)

theorem raised (w : Wire A K Γ Δ) (k : Lev) {a : Form (k::g)} (m : a ∈ more k Γ) :
    rel A a ∈ more k Δ := by
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp m
  exact relUp A b k ▸ more_mem k (w.get j)

theorem num (w : Wire A K Γ Δ) : Wire A K (more n Γ) (more n Δ) := by
  refine ⟨fun m => w.raised n m,?_⟩
  intro e i v
  cases v with
  | s v =>
    have p := more_mem n (w.haveAll (by simp only [high] at e; omega) v)
    rw [Form.up,okRen] at p; exact p

theorem pos (w : Wire A K Γ Δ) (i : Lev) :
    Wire A K (more (pwr i) Γ) (ok A .z :: more (pwr i) Δ) := by
  refine ⟨fun m => .tail _ (w.raised _ m),?_⟩
  intro e j v
  cases v with
  | z => exact .head _
  | s v =>
    have p := more_mem (pwr i) (w.haveAll (by simp only [high] at e; omega) v)
    rw [Form.up,okRen] at p; exact .tail _ p

theorem fresh (w : Wire A K Γ Δ) {a : Form (k::g)} (m : Form.ex k a ∈ Γ)
    (p : ∀ {Ω : Hyps (k::g)}, Wire A K (a::more k Γ) Ω → RTree (wid M) P d Ω) :
    RTree (wid M) P (d+2) Δ := by
  cases k with
  | n => exact (.fresh (a:=rel A a) (w.get m) (p (w.num.cons a)) : RTree (wid M) P (d+1) Δ).taller (by omega)
  | pwr i =>
    refine .fresh (a:=(ok A .z).conj (rel A a)) (w.get m) (.pair (.head _) ?_)
    refine .thin (Nat.le_refl _) ?_ (p ((w.pos i).cons a))
    intro b j; simp only [List.mem_cons] at *; grind only
end Wire

namespace Frame

theorem bound (f : Frame A K M P d) : 8*K+180 ≤ M := by have := f.size n; omega

theorem fitRel (f : Frame A K M P d) {a : Form g} (l : Fit K (tr a)) : Fit (wid M) (tr (rel A a)) := by
  obtain ⟨r,z⟩ := l
  have h := f.bound
  have := rankRel A (M:=M-(8*K+180)) (fun i => by have := f.size i; omega) a
  unfold Fit wid; constructor <;> omega

theorem useAt (f : Frame A K M P d) (w : Wire A K Γ Δ) {a : Form (k::g)} (x : V g k)
    (l : Fit K (tr (a.atV x))) (m : (Form.ex k a).neg ∈ Γ)
    (p : ∀ {Ω : Hyps g}, Wire A K ((a.atV x).neg::Γ) Ω → RTree (wid M) P e Ω) :
    RTree (wid M) P (e+2) Δ := by
  have t := f.fitRel l
  rw [← relAt] at t
  have q := p (w.cons (a.atV x).neg)
  rw [rel,← relAt] at q
  cases k with
  | n => exact (.useAt (a:=rel A a) x t (w.get m) q : RTree (wid M) P (e+1) Δ).taller (by omega)
  | pwr i =>
    have j := w.haveAll l.2 x
    have b := f.size i
    have v := f.bound
    have s : Fit (wid M) (tr (ok A x)) := by
      have := rank_sz (ok A x)
      rw [okSize] at this
      exact ⟨by unfold wid; omega,t.2⟩
    let F : Form (pwr i::g) := (ok A .z).conj (rel A a)
    have r : F.atV x = (ok A x).conj ((rel A a).atV x) := by
      simp only [F,Form.atV,Form.ren,okRen]; rfl
    refine .useAt (a:=F) x ?_ (w.get m) ?_
    · rw [r]; exact ⟨by have := s.1; have := t.1; simp only [tr,rank]; omega,s.2⟩
    · rw [r]
      refine .branch s t (.head _) ?_ (.thin (Nat.le_refl _) ?_ q)
      · exact (RTree.clash _ (.tail _ (.tail _ j)) (.head _)).taller (Nat.zero_le _)
      · intro b i; rcases List.mem_cons.mp i with rfl|i
        · exact .head _
        · exact .tail _ (.tail _ i)

theorem nonempty (f : Frame A K M P d) (w : Wire A K Γ Δ) (k : Lev)
    (p : ∀ {Ω : Hyps (k::g)}, Wire A K (more k Γ) Ω → RTree (wid M) P e Ω) :
    RTree (wid M) P (max d e+2) Δ := by
  by_cases h : high (k::g) < K
  · cases k with
    | n => exact .nonempty n ((p w.num).taller (by omega))
    | pwr i =>
      simp only [high] at h
      let F : Form g := .ex (pwr i) (ok A .z)
      have t := f.bound
      have s : Small M (g:=g) [] := ⟨by omega,by omega,by simp⟩
      have z : sz F ≤ M := by have := f.size i; simp only [F,sz,okSize]; omega
      refine .cut F (s.fit z) (.fresh (a:=ok A .z) (.head _) ?_) ?_
      · refine .thin (Nat.le_max_right d e) ?_ (p (w.pos i))
        intro b m; rcases List.mem_cons.mp m with rfl|m
        · exact .head _
        · exact .tail _ (.tail _ m)
      · refine .thin (by omega : d ≤ max d e+1) ?_ (f.witness i (by omega) s z)
        intro b m; exact List.mem_cons.mpr (.inl (List.mem_singleton.mp m))
  · exact .nonempty k ((p ⟨fun m => w.raised k m,fun b => False.elim (h b)⟩).taller (by omega))
end Frame

#print axioms Frame.nonempty
end FiniteTypes.Guard
