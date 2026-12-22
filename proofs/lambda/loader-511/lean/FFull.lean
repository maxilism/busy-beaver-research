-- maxilism | CC BY 4.0
import FClosed

/-! The loop-free counter has the witness property for hzyhhzy's full raw calculus, induction included. Number
    quantifiers are relativised to N. -/
set_option autoImplicit false
namespace BBZ.Free
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {k : Lev} {g b : Ctx} {A C : Form g} {Γ Δ : Hyps g}

def rel : {g : Ctx} → Form g → Form g
  | _, .ar a => .ar a
  | _, .mem x y => .mem x y
  | _, .neg A => .neg (rel A)
  | _, .conj A C => .conj (rel A) (rel C)
  | _, .ex n A => .ex n (.conj (isN .z) (rel A))
  | _, .ex (pwr k) A => .ex (pwr k) (rel A)

theorem rel_ren (ρ : Ren g b) (A : Form g) : rel (A.ren ρ) = (rel A).ren ρ := by
  induction A generalizing b with
  | ar => rfl
  | mem => rfl
  | neg _ ih => simp only [Form.ren,rel,ih]
  | conj _ _ ia ib => simp only [Form.ren,rel,ia,ib]
  | ex k _ ih =>
    cases k with
    | n => simp only [Form.ren,rel,ih,isN_ren]; rfl
    | pwr k => simp only [Form.ren,rel,ih]

def ctxN : (g : Ctx) → Hyps g
  | [] => []
  | n::g => isN .z::more n (ctxN g)
  | pwr k::g => more (pwr k) (ctxN g)
theorem ctxN_mem : {g : Ctx} → (x : VN g) → isN x ∈ ctxN g
  | n::_, .z => .head _
  | n::_, .s x => .tail _ (up_mem (k:=n) (ctxN_mem x))
  | pwr k::_, .s x => up_mem (k:=pwr k) (ctxN_mem x)

def zeroF' (g : Ctx) : Numeric (n::g) := fun _ => True

/-- The translated branch: relativised assertions, and all number variables in N. -/
def G (Γ : Hyps g) : Hyps g := Γ.map rel ++ ctxN g
theorem G_in (h : A ∈ Γ) : rel A ∈ G Γ := List.mem_append_left _ (List.mem_map.mpr ⟨A,h,rfl⟩)
theorem G_num (x : VN g) : isN x ∈ G Γ := List.mem_append_right _ (ctxN_mem x)
theorem G_sub (s : ∀ a ∈ Γ, a ∈ Δ) : ∀ a ∈ G Γ, a ∈ G Δ := by
  intro a h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a1,h1,rfl⟩ := List.mem_map.mp h; exact G_in (s a1 h1)
  · exact List.mem_append_right _ h
theorem G_set (k : Lev) : ∀ a ∈ G (more (pwr k) Γ), a ∈ more (pwr k) (G Γ) := by
  intro a h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a1,h1,rfl⟩ := List.mem_map.mp h
    obtain ⟨a2,h2,rfl⟩ := List.mem_map.mp h1
    rw [Form.up,rel_ren]
    exact up_mem (G_in h2)
  · obtain ⟨a1,h1,rfl⟩ := List.mem_map.mp h
    exact up_mem (List.mem_append_right _ h1)
theorem G_more : ∀ a ∈ G (more n Γ), a = isN .z ∨ a ∈ more n (G Γ) := by
  intro a h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a1,h1,rfl⟩ := List.mem_map.mp h
    obtain ⟨a2,h2,rfl⟩ := List.mem_map.mp h1
    rw [Form.up,rel_ren]
    exact .inr (up_mem (G_in h2))
  · rcases List.mem_cons.mp h with rfl|h
    · exact .inl rfl
    · obtain ⟨a1,h1,rfl⟩ := List.mem_map.mp h
      exact .inr (up_mem (List.mem_append_right _ h1))

theorem relNumber (r : Cap g) (a : Numeric (n::g)) (t : Total r a)
    (p : Refutes (G (.ar a::more n Γ))) : Refutes (G Γ) := by
  refine .number r (fun v => a v ∧ v .z ≤ r.val (fun i => v (.s i))) ?_ ?_
  · intro e
    obtain ⟨x,l,h⟩ := t e
    exact ⟨x,l,h,l⟩
  refine .natCap r (fun v => .s v) .z (fun x => .tail _ (up_mem (k:=n) (G_num x)))
    (fun v q => (q.1 _ (.head _)).2) ?_
  refine .know a (fun v q _ => (q _ (.tail _ (.head _))).1) (p.thin ?_)
  intro D h
  rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  rcases G_more D h with rfl|h
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.tail _ h))

theorem relInduction (a : Form (n::g)) (x : VN g) (i : (a.atV x).neg ∈ Γ)
    (u : Refutes (G (zeroF .z::a.neg::more n Γ)))
    (v : Refutes (G (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ)))) :
    Refutes (G Γ) := by
  let A : Form (n::g) := .conj (isN .z) (rel a)
  have na : ((rel a).atV x).neg ∈ G Γ := by
    have h := G_in i
    rw [rel,Form.atV,rel_ren] at h
    exact h
  refine .cut (A:=A.atV x) ?_ ?_
  · refine .pair (A:=isN x) (C:=(rel a).atV x) (.head _) ?_
    exact .clash (A:=(rel a).atV x) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ na)))
  refine .ind A x (.tail _ (G_num x)) (.head _) ?_ ?_
  · refine .cut (A:=isN .z) ?_ (.natZero .z (.tail _ (.head _)) (.head _))
    refine .branch (A:=isN .z) (C:=rel a) (.tail _ (.tail _ (.head _)))
      (.clash (A:=isN .z) (.tail _ (.head _)) (.head _)) ?_
    refine u.thin ?_
    intro D h
    rcases List.mem_cons.mp h with rfl|h
    · exact .tail _ (.tail _ (.head _))
    rcases List.mem_cons.mp h with rfl|h
    · exact .head _
    rcases G_more D h with rfl|h
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
  · refine .pair (A:=isN (.s .z)) (C:=(rel a).up n) (.tail _ (.head _)) ?_
    refine .cut (A:=isN .z) ?_ (.natSucc (.s .z) .z (.tail _ (.head _))
      (.tail _ (.tail _ (.tail _ (.head _)))) (.head _))
    refine .branch (A:=isN .z) (C:=(rel a).ren (keepArg n n))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (.clash (A:=isN .z) (.tail _ (.head _)) (.head _)) ?_
    refine v.thin ?_
    intro D h
    rcases List.mem_cons.mp h with rfl|h
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    rcases List.mem_cons.mp h with rfl|h
    · have e : rel (a.up n) = (rel a).up n := rel_ren _ _
      rw [e]; exact .tail _ (.tail _ (.tail _ (.head _)))
    rcases List.mem_cons.mp h with rfl|h
    · rw [rel,rel_ren]; exact .head _
    rcases G_more D h with rfl|h
    · exact .tail _ (.head _)
    · obtain ⟨E,hE,rfl⟩ := List.mem_map.mp h
      rcases G_more E hE with rfl|hE
      · exact .tail _ (.tail _ (.head _))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (up_mem (k:=n) (.tail _ hE))))))))

theorem relCollect (a : Form (k::g)) (p : Refutes (G (setDef a::more (pwr k) Γ))) :
    Refutes (G Γ) := by
  apply Refutes.collect (rel a)
  cases k with
  | pwr k =>
    refine p.thin ?_
    intro D h
    rcases List.mem_cons.mp h with rfl|h
    · have e : rel (setDef a) = setDef (rel a) := by
        change Form.neg (.ex (pwr k) (.neg (.iffF _ (rel (a.ren (keepArg (pwr k) (pwr (pwr k)))))))) = _
        rw [rel_ren]; rfl
      rw [e]; exact .head _
    · exact .tail _ (G_set _ D h)
  | n =>
    refine .cut (A:=rel (setDef a)) (p.thin ?_) ?_
    · intro D h
      rcases List.mem_cons.mp h with rfl|h
      · exact .head _
      · exact .tail _ (.tail _ (G_set _ D h))
    let I : Form (n::pwr n::g) := .iffF (.mem (.s .z) .z) (rel (a.ren (keepArg n (pwr n))))
    refine .dn (A:=.ex n (.conj (isN .z) (.neg I))) (.head _) ?_
    refine .fresh (.head _) ?_
    refine .pair (.head _) ?_
    have d : (setDef (rel a)).ren (wk n) = (setDef (rel a)).up n := rfl
    refine .defs (A:=rel a) (wk n) .z
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
    have e : defAt (rel a) (wk n) .z = I := by
      unfold defAt
      change Form.iffF _ _ = Form.iffF _ _
      rw [rel_ren]
      congr 1
      exact ren_eq (fun v => by cases v <;> rfl) _
    rw [e]
    exact .clash (A:=I) (.head _) (.tail _ (.tail _ (.head _)))

/-- Every refutation of the full calculus, relativised, is refuted by the
    loop-free worlds. -/
theorem relativize (p : Close Γ) : Refutes (G Γ) := by
  induction p with
  | clash a i j => exact .clash (A:=rel a) (G_in i) (G_in j)
  | cut a _ _ u v => exact .cut (A:=rel a) u v
  | thin s _ u => exact u.thin (G_sub s)
  | @dn _ _ a i _ u => exact .dn (A:=rel a) (G_in i) u
  | @pair _ _ a c i _ u => exact .pair (A:=rel a) (C:=rel c) (G_in i) u
  | @branch _ _ a c i _ _ u v => exact .branch (A:=rel a) (C:=rel c) (G_in i) u v
  | @fresh g k Γ a i _ u =>
    cases k with
    | n =>
      refine .fresh (D:=.conj (isN .z) (rel a)) (G_in i) ?_
      refine .pair (A:=isN .z) (C:=rel a) (.head _) (u.thin ?_)
      intro D h
      rcases List.mem_cons.mp h with rfl|h
      · exact .tail _ (.head _)
      rcases G_more D h with rfl|h
      · exact .head _
      · exact .tail _ (.tail _ (.tail _ h))
    | pwr k =>
      refine .fresh (D:=rel a) (G_in i) (u.thin ?_)
      intro D h
      rcases List.mem_cons.mp h with rfl|h
      · exact .head _
      · exact .tail _ (G_set _ D h)
  | @useAt g k Γ a x i _ u =>
    have e : rel (a.atV x) = (rel a).atV x := rel_ren _ _
    have u' : Refutes (((rel a).atV x).neg::G Γ) := by rw [←e]; exact u
    cases k with
    | n =>
      refine .useAt (D:=.conj (isN .z) (rel a)) x (G_in i) ?_
      exact .branch (A:=isN x) (C:=(rel a).atV x) (.head _)
        (.clash (A:=isN x) (.tail _ (.tail _ (G_num x))) (.head _)) u'.skip
    | pwr k => exact .useAt (D:=rel a) x (G_in i) u'
  | @nonempty g Γ k _ u =>
    cases k with
    | n =>
      refine relNumber .zero (zeroF' g) (fun e => ⟨0,Nat.le_refl _,trivial⟩) (u.thin ?_)
      exact fun _ h => .tail _ h
    | pwr k => exact .nonempty (pwr k) (u.thin (G_set k))
  | arithmetic h =>
    refine .arithmetic fun v a b => h v (fun c i => a c (G_in i)) (fun c i => b c (G_in i))
  | number r a t _ u => exact relNumber r a t u
  | replace a x y i j _ u =>
    refine .replace (D:=rel a) (x:=x) (y:=y) (G_in i) ?_ ?_
    · have h := G_in j
      rw [Form.atV,rel_ren] at h
      exact h
    · have e : rel (a.atV y) = (rel a).atV y := rel_ren _ _
      rw [←e]; exact u
  | zero _ u => exact relNumber .zero _ (fun _ => ⟨0,Nat.le_refl _,rfl⟩) u
  | succ x _ u => exact relNumber (.more (.var x)) _ (fun v => ⟨v x+1,Nat.le_refl _,rfl⟩) u
  | pred x _ u => exact relNumber (.var x) _ (fun v => ⟨v x-1,Nat.sub_le _ _,rfl⟩) u
  | induction a x i _ _ u v => exact relInduction a x i u v
  | collect a _ u => exact relCollect a u

/-! ### Naming the number i costs only a few levels -/
def tw : Nat → Nat
  | 0 => 0
  | s+1 => 2^(tw s)
theorem tw_four (s : Nat) : 4*(s+4) ≤ tw (s+4) := by
  induction s with
  | zero => decide
  | succ s ih =>
    change 4*(s+1+4) ≤ 2^(tw (s+4))
    have a : ∀ t, 4 ≤ t → 4*t ≤ 2^t := by
      intro t h
      induction h with
      | refl => decide
      | @step m l hm => rw [Nat.pow_succ]; have : 4 ≤ m := l; omega
    have := a (tw (s+4)) (by omega)
    omega

/-- A world of height C+s refutes "i is not in N" for every i ≤ tw s. -/
theorem named : ∃ C, ∀ s i, i ≤ tw s → ∀ ⦃q c⦄ (W : World q c),
    C ≤ c → C+s ≤ W.h → C ≤ W.x → i ≤ W.x →
      ¬ Sat (.neg (isN .z)) W (en (nilEnv q c) i) := by
  obtain ⟨a,ha⟩ : Refutes [zeroF .z,.neg (isN (g:=[n]) .z)] :=
    .natZero .z (.head _) (.tail _ (.head _))
  obtain ⟨b,hb⟩ : Refutes [isN (g:=[n,n]) (.s .z),.ar fun v => v .z ≤ 2^(v (.s .z)),.neg (isN .z)] :=
    .natExp (.s .z) .z (.head _) (fun v q => q.1 _ (.tail _ (.head _)))
      (.clash (A:=isN .z) (.head _) (.tail _ (.tail _ (.tail _ (.head _)))))
  refine ⟨a+b+rank (isN (g:=[n]) .z)+high [n]+2,?_⟩
  intro s
  induction s with
  | zero =>
    intro i hi q c W hc hh hx ix no
    have i0 : i = 0 := Nat.le_zero.mp hi
    subst i0
    refine ha W _ (by omega) (by omega) (by omega) ((nil_wf W).push (k:=n) (v:=(0:Nat)) ix) ?_
    intro D h
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    rcases List.mem_cons.mp h with rfl|h
    · exact no
    · cases h
  | succ s ih =>
    intro i hi q c W hc hh hx ix no
    by_cases l : i ≤ tw s
    · exact ih i l W hc (by omega) hx ix no
    have ux : tw s ≤ W.x := by omega
    have wf : Wf W (en (nilEnv q c) (tw s)) := (nil_wf W).push (k:=n) (v:=(tw s:Nat)) ux
    obtain ⟨Y,y,d,_,sv,_⟩ := W.save (by omega)
    have na : Sat (.neg (isN .z)) Y (en (nilEnv q c) (tw s)) := by
      refine sv.neg (by omega) (by omega) wf ?_
      intro Z hz inc t
      have lz := inc.le
      refine hb Z (en (en (nilEnv q c) (tw s)) i) (by omega) (by omega) (by omega)
        ((wf.incl inc).push (k:=n) (v:=(i:Nat)) (Nat.le_trans ix lz)) ?_
      intro D h
      rcases List.mem_cons.mp h with rfl|h
      · exact (sat_up (k:=n) (isN .z) _).mpr t
      rcases List.mem_cons.mp h with rfl|h
      · exact hi
      rcases List.mem_cons.mp h with rfl|h
      · have t0 := no.incl inc
        have same : Sat (.neg (isN (g:=[n,n]) .z)) Z (en (en (nilEnv q c) (tw s)) i) ↔
            Sat (.neg (isN (g:=[n]) .z)) Z (en (nilEnv q c) i) := by
          let ρ : Ren [n] [n,n] := fun v => match v with | .z => .z | .s v => .s (.s v)
          have e := sat_ren ρ (.neg (isN (g:=[n]) .z)) Z (en (en (nilEnv q c) (tw s)) i)
          have p : pull ρ (en (en (nilEnv q c) (tw s)) i) = en (nilEnv q c) i := by
            funext _ v
            cases v with
            | z => rfl
            | s j => cases j
          rw [p] at e
          exact e
        exact same.mpr t0
      · cases h
    have ly := y.le
    exact ih (tw s) (Nat.le_refl _) Y hc (by omega) (by omega) (by omega) na

/-- hzyhhzy's witness theorem, unchanged calculus, for the loop-free counter. -/
theorem full_witness {R : Nat → Nat → Prop} (d : Close [(bound R).neg]) :
    ∃ N, ∀ i, N ≤ i → ∃ w, w ≤ B i ∧ R i w := by
  obtain ⟨m,p⟩ := relativize d
  obtain ⟨C,hC⟩ := named
  let M := m+C+rank (isN (g:=[n]) .z)+high [n]+rank (.ex n (.conj (isN .z) (.ar fun v => R (v (.s .z)) (v .z))) : Form [n])+4
  refine ⟨4*M+40,?_⟩
  intro i hi
  obtain ⟨W,h,nx⟩ := initial i (M+(i/4+4)) (by omega) (by omega)
  apply Classical.byContradiction
  intro no
  have ltw : i ≤ tw (i/4+4) := by have := tw_four (i/4); omega
  let e := nilEnv (B i + 1) (M+(i/4+4))
  let E : Form [n] := .ex n (.conj (isN .z) (.ar fun v => R (v (.s .z)) (v .z)))
  have bad : ∀ U : World (B i+1) (M+(i/4+4)), ¬ Sat E U (en e i) := by
    intro U t
    obtain ⟨w,b,_,r⟩ := t
    exact no ⟨w,Nat.le_of_lt_succ (Nat.lt_of_le_of_lt b U.less),r⟩
  have actE : ∀ f, act f (en e i) = en e i := by
    intro f
    funext _ v
    cases v with
    | z => rfl
    | s j => cases j
  have actN : ∀ f, act f e = e := by intro f; funext _ v; cases v
  have a : ∀ U : World (B i+1) (M+(i/4+4)), Sat (.neg E) U (en e i) := by
    intro U Y f _ t
    rw [actE] at t
    exact bad Y t
  have wf : Wf W (en e i) := (nil_wf W).push (k:=n) (v:=(i:Nat)) nx
  obtain ⟨Y,y,hd,_,sv,_⟩ := W.save (by omega)
  have ly := y.le
  have na : Sat (.neg (isN .z)) Y (en e i) := by
    refine sv.neg (by omega) (by omega) wf ?_
    intro Z hz inc t
    have lz := inc.le
    have nx0 : Sat (.neg (.neg (.ex n (.conj (isN .z) (.neg E))))) Z e := by
      intro U f ex u
      have t' := (t.sub (ex.weaken (k:=rank (isN (g:=[n]) .z)) (by simp only [rank]; omega)))
      rw [actE] at t'
      have x : Sat (.ex n (.conj (isN .z) (.neg E))) U e :=
        ⟨i,Nat.le_trans nx (Nat.le_trans lz ex.le),t',a U⟩
      rw [actN] at u
      exact u.conflict x
    refine p Z e (by omega) (by omega) (by omega) (nil_wf Z) ?_
    intro D h
    rcases List.mem_cons.mp h with rfl|h
    · exact nx0
    · cases h
  exact hC _ i ltw Y (by omega) (by omega) (by omega) (by omega) na
end
end BBZ.Free
