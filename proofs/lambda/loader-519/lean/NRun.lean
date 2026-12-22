-- maxilism | CC BY 4.0
import NBeta

/-! From a run of the head machine to beta reduction of the term itself.
    Independent of any particular term.

    `exact_of_num`: a term that realizes `Num d`, d ≥ 2, reduces to λf.λx.f^d x.
    `bounds_of_marks`: a term whose run on two equal markers yields d ≥ 2 has a
    normal form of size between 4d+6 and 5d+7. Two equal markers cannot give more:
    see `swapped`.

    The machine and `Num` are hzyhhzy's (Head.lean, Church.lean). -/
set_option autoImplicit false
namespace BBZ.Beta
open BBZ.Head
open BBZ.Head.E

/-! ### Runs with a step count -/
inductive RunK : Nat → Cl → Stack → Nat → Prop where
  | zero {k} : RunK k .mark [] 0
  | next {k x d} : RunK k x [] d → RunK (k+1) .mark [x] (d+1)
  | hit {k e x s d} : RunK k x s d → RunK (k+1) (.close (.var 0) (x::e)) s d
  | miss {k e x s d j} : RunK k (.close (.var j) e) s d →
      RunK (k+1) (.close (.var (j+1)) (x::e)) s d
  | lam {k e x s d t} : RunK k (.close t (x::e)) s d →
      RunK (k+1) (.close (.lam t) e) (x::s) d
  | ap {k e s d p q} : RunK k (.close p e) (.close q e :: s) d →
      RunK (k+1) (.close (.ap p q) e) s d
theorem count {c : Cl} {s : Stack} {d : Nat} (h : Runs c s d) : ∃ k, RunK k c s d := by
  induction h with
  | zero => exact ⟨0,.zero⟩
  | next _ ih => obtain ⟨k,h⟩ := ih; exact ⟨k+1,.next h⟩
  | hit _ ih => obtain ⟨k,h⟩ := ih; exact ⟨k+1,.hit h⟩
  | miss _ ih => obtain ⟨k,h⟩ := ih; exact ⟨k+1,.miss h⟩
  | lam _ ih => obtain ⟨k,h⟩ := ih; exact ⟨k+1,.lam h⟩
  | ap _ ih => obtain ⟨k,h⟩ := ih; exact ⟨k+1,.ap h⟩
theorem runs_unique {c : Cl} {s : Stack} {d d' : Nat} (h : Runs c s d) (k : Runs c s d') :
    d = d' := by
  induction h generalizing d' with
  | zero => cases k; rfl
  | next _ ih => cases k with | next k => rw [ih k]
  | hit _ ih => cases k with | hit k => exact ih k
  | miss _ ih => cases k with | miss k => exact ih k
  | lam _ ih => cases k with | lam k => exact ih k
  | ap _ ih => cases k with | ap k => exact ih k

/-! ### Reading closures as terms
H says which closures stand for which free variables. -/
inductive Dec (H : Cl → E → Prop) : Cl → E → Prop where
  | base {c t} : H c t → Dec H c t
  | clos {e : Env} {s : Nat → E} (p : E) :
      (∀ (j : Nat) (c : Cl), e[j]? = some c → Dec H c (s j)) → Dec H (.close p e) (sub s p)
inductive DecL (H : Cl → E → Prop) : Stack → List E → Prop where
  | nil : DecL H [] []
  | cons {c t s ts} : Dec H c t → DecL H s ts → DecL H (c::s) (t::ts)
def apps : E → List E → E
  | t, [] => t
  | t, u::us => apps (.ap t u) us
theorem Reds.apps {t u : E} (h : Reds t u) : ∀ ts, Reds (apps t ts) (Beta.apps u ts)
  | [] => h
  | v::vs => (h.left v).apps vs

variable {H H' : Cl → E → Prop}
theorem Dec.weak (up : ∀ c t, H c t → H' c (ren Nat.succ t)) {c : Cl} {t : E}
    (h : Dec H c t) : Dec H' c (ren Nat.succ t) := by
  induction h with
  | base h => exact .base (up _ _ h)
  | clos p _ ih => rw [ren_sub]; exact .clos p ih

/-- The environment after a lambda has met the argument x. -/
theorem env_cons {e : Env} {s : Nat → E} {x : Cl} {t : E} (hx : Dec H x t)
    (h : ∀ (j : Nat) (c : Cl), e[j]? = some c → Dec H c (s j)) :
    ∀ (j : Nat) (c : Cl), (x::e)[j]? = some c → Dec H c (cons t s j) := by
  intro j c a
  cases j with
  | zero => simp at a; subst a; exact hx
  | succ j => exact h j c (by simpa using a)
/-- The environment after a lambda has met a probe, which becomes the new variable 0. -/
theorem env_ups {e : Env} {s : Nat → E} {x : Cl} (hx : H' x (.var 0))
    (up : ∀ c t, H c t → H' c (ren Nat.succ t))
    (h : ∀ (j : Nat) (c : Cl), e[j]? = some c → Dec H c (s j)) :
    ∀ (j : Nat) (c : Cl), (x::e)[j]? = some c → Dec H' c (ups s j) := by
  intro j c a
  cases j with
  | zero => simp at a; subst a; exact .base hx
  | succ j => exact (h j c (by simpa using a)).weak up

/-- One machine step in a closure, seen as beta reduction. The stack is u ++ w, where
    only u is read as terms. Either the step stays within u, or a lambda meets w. -/
theorem closure_step {k d : Nat} {p : E} {e : Env} {s : Nat → E} {u w : Stack} {ts : List E}
    (r : RunK k (.close p e) (u++w) d)
    (he : ∀ (j : Nat) (c : Cl), e[j]? = some c → Dec H c (s j)) (hu : DecL H u ts) :
    (∃ k' c' u' t' ts', k' < k ∧ RunK k' c' (u'++w) d ∧ Dec H c' t' ∧ DecL H u' ts' ∧
      Reds (apps (sub s p) ts) (apps t' ts')) ∨
    (∃ k' q x w', k' < k ∧ u = [] ∧ ts = [] ∧ p = .lam q ∧ w = x::w' ∧
      RunK k' (.close q (x::e)) w' d) := by
  cases p with
  | var j =>
    cases e with
    | nil => cases r
    | cons x e =>
      left
      cases j with
      | zero =>
        cases r with
        | @hit k _ _ _ _ r =>
          exact ⟨k,x,u,s 0,ts,Nat.lt_succ_self _,r,he 0 x rfl,hu,.refl _⟩
      | succ j =>
        cases r with
        | @miss k _ _ _ _ _ r =>
          exact ⟨k,_,u,sub (fun i => s (i+1)) (.var j),ts,Nat.lt_succ_self _,r,
            .clos _ (fun i c a => he (i+1) c (by simpa using a)),hu,.refl _⟩
  | ap p q =>
    left
    cases r with
    | @ap k _ _ _ _ _ r =>
      exact ⟨k,_,.close q e::u,sub s p,sub s q::ts,Nat.lt_succ_self _,r,.clos _ he,
        .cons (.clos _ he) hu,.refl _⟩
  | lam q =>
    cases hu with
    | nil =>
      right
      cases w with
      | nil => cases r
      | cons x w =>
        cases r with
        | @lam k _ _ _ _ _ r => exact ⟨k,q,x,w,Nat.lt_succ_self _,rfl,rfl,rfl,rfl,r⟩
    | @cons x t u ts hx hu =>
      left
      cases r with
      | @lam k _ _ _ _ _ r =>
        refine ⟨k,_,u,sub (cons t s) q,ts,Nat.lt_succ_self _,r,.clos _ (env_cons hx he),hu,?_⟩
        have b : Reds (.ap (sub s (.lam q)) t) (sub (cons t s) q) := by
          rw [←inst_ups]; exact .one (.beta _ _)
        exact b.apps ts

/-! ### The shape of the result -/
/-- n heads allowed by A, then one variable allowed by L. -/
inductive Tree (A L : Nat → Prop) : E → Nat → Prop where
  | leaf {i} : L i → Tree A L (.var i) 0
  | node {i t n} : A i → Tree A L t n → Tree A L (.ap (.var i) t) (n+1)

/-- What the two closures F and X must do when they reach the head. F is read as the
    index 1 and X as the index 0; v is the number observed at the end. -/
structure Probe (F X : Cl) (A L : Nat → Prop) (v : Nat) : Prop where
  head : ∀ {k s d}, RunK k F s d → (L 1 ∧ s = [] ∧ d = v) ∨
    (A 1 ∧ ∃ y k' d', s = [y] ∧ d = d'+1 ∧ k' < k ∧ RunK k' y [] d')
  last : ∀ {k s d}, RunK k X s d → (L 0 ∧ s = [] ∧ d = v) ∨
    (A 0 ∧ ∃ y k' d', s = [y] ∧ d = d'+1 ∧ k' < k ∧ RunK k' y [] d')

section
variable {F X : Cl} {A L : Nat → Prop} {v : Nat}

/-- Readings before, between and after the two binders. -/
def H0 (_ : Cl) (_ : E) : Prop := False
def H1 (F : Cl) (c : Cl) (t : E) : Prop := c = F ∧ t = .var 0
def H2 (F X : Cl) (c : Cl) (t : E) : Prop := (c = F ∧ t = .var 1) ∨ (c = X ∧ t = .var 0)

/-- Both arguments consumed. -/
theorem phase2 (P : Probe F X A L v) : ∀ k c s d t ts, RunK k c s d → Dec (H2 F X) c t →
    DecL (H2 F X) s ts → ∃ T n, Reds (apps t ts) T ∧ Tree A L T n ∧ d = v+n := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c s d t ts r hc hs
    have base : ∀ i, t = .var i → ((L i ∧ s = [] ∧ d = v) ∨
        (A i ∧ ∃ y k' d', s = [y] ∧ d = d'+1 ∧ k' < k ∧ RunK k' y [] d')) →
        ∃ T n, Reds (apps t ts) T ∧ Tree A L T n ∧ d = v+n := by
      rintro i rfl (⟨l,rfl,rfl⟩|⟨a,y,k',d',rfl,rfl,lt,r'⟩)
      · cases hs; exact ⟨_,0,.refl _,.leaf l,rfl⟩
      · cases hs with
        | cons hy hn =>
          cases hn
          obtain ⟨T,n,x,y,z⟩ := ih k' lt _ _ _ _ _ r' hy .nil
          exact ⟨_,n+1,x.right _,.node a y,by omega⟩
    cases hc with
    | base h =>
      rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
      · exact base 1 h (P.head r)
      · exact base 0 h (P.last r)
    | @clos e _ p he =>
      have r' : RunK k (.close p e) (s++[]) d := by rwa [List.append_nil]
      rcases closure_step r' he hs with ⟨k',c',u',t',ts',lt,r',hc',hu',red⟩|⟨_,_,_,_,_,_,_,_,no,_⟩
      · rw [List.append_nil] at r'
        obtain ⟨T,n,x,y,z⟩ := ih k' lt _ _ _ _ _ r' hc' hu'
        exact ⟨T,n,red.trans x,y,z⟩
      · cases no

/-- One argument consumed. The run could stop here, at a normal form with a single
    leading lambda, only when the result is v+1. -/
theorem phase1 (P : Probe F X A L v) : ∀ k c u d t ts, RunK k c (u++[X]) d → v+2 ≤ d →
    Dec (H1 F) c t → DecL (H1 F) u ts →
    ∃ T n, Reds (apps t ts) (.lam T) ∧ Tree A L T n ∧ d = v+n := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c u d t ts r big hc hu
    cases hc with
    | base h =>
      obtain ⟨rfl,rfl⟩ := h
      rcases P.head r with ⟨_,no,_⟩|⟨_,y,k',d',e,rfl,_,r'⟩
      · simp at no
      · cases u with
        | cons a u => simp at e
        | nil =>
          have e : X = y := by simpa using e
          subst e
          rcases P.last r' with ⟨_,_,e⟩|⟨_,_,_,_,no,_⟩
          · omega
          · cases no
    | clos p he =>
      rcases closure_step r he hu with ⟨k',c',u',t',ts',lt,r',hc',hu',red⟩|
        ⟨k',q,x,w',lt,rfl,rfl,rfl,ew,r'⟩
      · obtain ⟨T,n,x,y,z⟩ := ih k' lt _ _ _ _ _ r' big hc' hu'
        exact ⟨T,n,red.trans x,y,z⟩
      · cases ew
        obtain ⟨T,n,x,y,z⟩ := phase2 P k' _ _ _ _ _ r'
          (.clos q (env_ups (H':=H2 F X) (.inr ⟨rfl,rfl⟩)
            (by rintro c t ⟨rfl,rfl⟩; exact .inl ⟨rfl,rfl⟩) he)) .nil
        exact ⟨T,n,x.under,y,z⟩

/-- No argument consumed. -/
theorem phase0 (P : Probe F X A L v) : ∀ k c u d t ts, RunK k c (u++[F,X]) d → v+2 ≤ d →
    Dec H0 c t → DecL H0 u ts →
    ∃ T n, Reds (apps t ts) (.lam (.lam T)) ∧ Tree A L T n ∧ d = v+n := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c u d t ts r big hc hu
    cases hc with
    | base h => exact h.elim
    | clos p he =>
      rcases closure_step r he hu with ⟨k',c',u',t',ts',lt,r',hc',hu',red⟩|
        ⟨k',q,x,w',lt,rfl,rfl,rfl,ew,r'⟩
      · obtain ⟨T,n,x,y,z⟩ := ih k' lt _ _ _ _ _ r' big hc' hu'
        exact ⟨T,n,red.trans x,y,z⟩
      · cases ew
        obtain ⟨T,n,x,y,z⟩ := phase1 P k' _ [] _ _ _ r' big
          (.clos q (env_ups (H':=H1 F) ⟨rfl,rfl⟩ (fun _ _ h => h.elim) he)) .nil
        exact ⟨T,n,x.under,y,z⟩

/-- A run of M on the probes F, X that yields at least v+2 gives the normal form of M. -/
theorem reads (P : Probe F X A L v) {M : E} {d : Nat} (r : Runs (.close M []) [F,X] d)
    (big : v+2 ≤ d) : ∃ T n, Reds M (.lam (.lam T)) ∧ Tree A L T n ∧ d = v+n := by
  obtain ⟨k,r⟩ := count r
  have h : Dec H0 (.close M []) (sub .var M) := .clos M (fun j c a => by simp at a)
  rw [sub_var] at h
  exact phase0 P k _ [] _ _ [] r big h .nil
end

theorem Tree.normal {A L : Nat → Prop} {T : E} {n : Nat} (h : Tree A L T n) : Normal T := by
  induction h with
  | leaf _ => exact normal_var _
  | node _ _ ih => exact normal_head _ ih

/-! ### Two equal markers -/
theorem marks : Probe .mark .mark (· ≤ 1) (· ≤ 1) 0 := by
  have h : ∀ i, i ≤ 1 → ∀ {k s d}, RunK k .mark s d → (i ≤ 1 ∧ s = [] ∧ d = 0) ∨
      (i ≤ 1 ∧ ∃ y k' d', s = [y] ∧ d = d'+1 ∧ k' < k ∧ RunK k' y [] d') := by
    intro i l k s d r
    cases r with
    | zero => exact .inl ⟨l,rfl,rfl⟩
    | next r => exact .inr ⟨l,_,_,_,rfl,rfl,Nat.lt_succ_self _,r⟩
  exact ⟨h 1 (by decide),h 0 (by decide)⟩

/-- Any term whose run on two equal markers yields d ≥ 2 has a normal form, of
    size between 4d+6 and 5d+7. -/
theorem bounds_of_marks {M : E} {d : Nat} (r : Runs (.close M []) [.mark,.mark] d)
    (two : 2 ≤ d) : ∃ P, Reds M P ∧ Normal P ∧ 4*d+6 ≤ size P ∧ size P ≤ 5*d+7 := by
  obtain ⟨T,n,red,h,e⟩ := reads marks r (by omega)
  have b : 4*n+2 ≤ size T ∧ size T ≤ 5*n+3 := by
    clear e red
    induction h with
    | leaf l => simp only [size]; omega
    | node a _ ih => simp only [size]; omega
  refine ⟨_,red,normal_lam (normal_lam h.normal),?_,?_⟩ <;> simp only [size] <;> omega

/-- `λa.λb. b (a b)`: two equal markers yield 2, but the normal form is not a numeral
    and has 15 bits, not 5*2+6. So the exact size needs more than that one run. -/
def swapped : E := .lam (.lam (.ap (.var 0) (.ap (.var 1) (.var 0))))
theorem swapped_runs : Runs (.close swapped []) [.mark,.mark] 2 :=
  .lam (.lam (.ap (.hit (.next (.ap (.miss (.hit (.next (.hit .zero)))))))))
theorem swapped_normal : Normal swapped :=
  normal_lam (normal_lam (normal_head _ (normal_head _ (normal_var _))))
theorem swapped_size : size swapped = 15 := rfl

/-! ### Two different probes -/
/-- `λz. c z`: adds one to its argument and cannot run without one. -/
def probeF : Cl := .close (.lam (.ap (.var 1) (.var 0))) [.mark]
/-- `c c`: yields 1 and cannot take an argument. -/
def probeX : Cl := .close (.ap (.var 0) (.var 0)) [.mark]
theorem probes : Probe probeF probeX (· = 1) (· = 0) 1 where
  head := by
    intro k s d r
    right
    cases r with
    | lam r => cases r with
      | ap r => cases r with
        | miss r => cases r with
          | hit r => cases r with
            | next r => cases r with
              | hit r => exact ⟨rfl,_,_,_,rfl,rfl,by omega,r⟩
  last := by
    intro k s d r
    left
    cases r with
    | ap r => cases r with
      | hit r => cases r with
        | next r => cases r with
          | hit r => cases r with
            | zero => exact ⟨rfl,rfl,rfl⟩

theorem probe_run {M : E} {d : Nat} (h : Has [] M (Num d)) :
    Runs (.close M []) [probeF,probeX] (d+1) := by
  refine numeral h (fun i => fun s m => s = [] ∧ m = i+1)
    ⟨_,_,rfl,?_,_,_,rfl,?_,rfl,rfl⟩
  · apply universal
    rintro i s m ⟨z,u,rfl,hz,rfl,rfl⟩
    exact .lam (.ap (.miss (.hit (.next (.hit (hz ⟨rfl,rfl⟩))))))
  · rintro s m ⟨rfl,rfl⟩
    exact .ap (.hit (.next (.hit .zero)))

/-- One run on the two different probes fixes the normal form: it is λf.λx.f^d x. -/
theorem church_of_probes {M : E} {d : Nat} (r : Runs (.close M []) [probeF,probeX] (d+1))
    (two : 2 ≤ d) : Reds M (church d) := by
  obtain ⟨T,n,red,h,e⟩ := reads probes r (by omega)
  have a : T = tower n := by
    clear e red
    induction h with
    | leaf l => rw [l]; rfl
    | node a _ ih => rw [a,ih]; rfl
  rw [a,show n = d by omega] at red
  exact red

/-- A term that realizes the number d ≥ 2 reduces to λf.λx.f^d x. This is its only
    normal form, and it has 5d+6 bits. -/
theorem exact_of_num {M : E} {d : Nat} (h : Has [] M (Num d)) (two : 2 ≤ d) :
    Reds M (church d) ∧ Normal (church d) ∧ size (church d) = 5*d+6 ∧
    ∀ Q, Reds M Q → Normal Q → Q = church d := by
  have r := church_of_probes (probe_run h) two
  exact ⟨r,church_normal d,church_size d,
    fun Q a b => (normal_unique r (church_normal d) a b).symm⟩
end BBZ.Beta
