-- maxilism | CC BY 4.0
import SimC
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CSource
open Loader
variable {o : Bool}

-- the parts of the body of the while loop: D's body is pre, X1, X2, X3 joined by commas
def pre : Ex := match bodyD with | .comma (.comma (.comma p _) _) _ => p | _ => .num 0
def X1 : Ex := match bodyD with | .comma (.comma (.comma _ p) _) _ => p | _ => .num 0
def X2 : Ex := match bodyD with | .comma (.comma _ p) _ => p | _ => .num 0
def X3 : Ex := match bodyD with | .comma _ p => p | _ => .num 0
theorem body_eq : bodyD = .comma (.comma (.comma pre X1) X2) X3 := rfl
def Y1 : Ex := match X1 with | .or _ (.comma p _) => p | _ => .num 0
def Y2 : Ex := match X1 with | .or _ (.comma _ p) => p | _ => .num 0
theorem X1_eq : X1 = .or (.bin .sub (.var .c) (.var .r)) (.comma Y1 Y2) := rfl

theorem n1 : ((1:Nat):Int) = 1 := rfl
theorem n4 : ((4:Nat):Int) = 4 := rfl

/-- From memory m, expression e ends in the state s' of the model (f and d and a unchanged). -/
def Ends (o : Bool) (k : Nat) (e : Ex) (g : Gl) (s s' : St) (f d : Option Int) : Prop :=
  ∃ w r', ev (fn o k) o e (mem g s f d) = some (w,mem ⟨r',g.a⟩ s' f d)

/-- The first part of `two`, copied from Loader.lean. -/
def appl (f auxTerm aux : Nat) (s : St) : Option St := do
    if (← left f s.type) ≠ 0 then return s
    let r ← right f s.type
    if (← left f r) ≠ aux then return s
    let xx := s.xx/2
    if xx%2 = 0 then return {s with xx := xx}
    let type ← subst f 4 auxTerm 4 (← right f r)
    let term ← apply f s.term auxTerm
    return {s with xx := xx, type := type, term := term}

theorem end1 {f k d fa : Nat} {s s' : St} (h : appl f d fa s = some s') (l : f+1 ≤ k) (g : Gl) : Ends o k Y1 g s s' (some (fa:Int)) (some (d:Int)) := by
  unfold appl at h
  obtain ⟨lu,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ru,h2,eL⟩ := cL (o:=o) h1
  have eL := fun g => eL (k:=k) g (by omega)
  by_cases c1 : lu = 0
  · subst c1
    rw [ite_eq_right (by simp)] at h
    obtain ⟨ru',h2',h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : ru = ru' := Option.some.inj (h2.symm.trans h2')
    obtain ⟨lr,h3,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rr,h4,eL2⟩ := cL (o:=o) h3
    have eL2 := fun g => eL2 (k:=k) g (by omega)
    by_cases c2 : lr = fa
    · subst c2
      rw [ite_eq_right (by simp)] at h
      have z : ((0:Nat):Int) = 0 := rfl
      by_cases c3 : s.xx/2%2 = 0
      · rw [ite_eq_left c3] at h; cases h
        unfold Ends
        cases o <;> simp only [Y1,X1,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,eL,eL2,sub_int,Int.sub_self,ne_eq,not_true_eq_false,ite_false,z,two_num,div2,mod2,c3] <;> exact ⟨_,_,rfl⟩
      · have c3 : s.xx/2%2 = 1 := by omega
        rw [ite_eq_right (by omega)] at h
        obtain ⟨rr',h4',h⟩ := Option.bind_eq_some_iff.mp h
        obtain rfl : rr = rr' := Option.some.inj (h4.symm.trans h4')
        obtain ⟨ty,h5,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨te,h6,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨ρ1,s1⟩ := (gS (o:=o) h5 (by decide) l).fun
        obtain ⟨ρ2,s2⟩ := (gA (o:=o) h6 l).fun
        simp only [n4] at s1
        have one : ¬ (1:Int) = 0 := by decide
        unfold Ends
        cases o <;> simp only [Y1,X1,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,eL,eL2,sub_int,Int.sub_self,ne_eq,not_true_eq_false,not_false_eq_true,ite_true,ite_false,z,two_num,div2,mod2,c3,n1,n4,s1,s2,one] <;> exact ⟨_,_,rfl⟩
    · rw [ite_eq_left c2] at h; cases h
      have c2 : ¬ (lr:Int) - fa = 0 := by omega
      have z : ((0:Nat):Int) = 0 := rfl
      unfold Ends
      cases o <;> simp only [Y1,X1,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,eL,eL2,sub_int,ne_eq,not_true_eq_false,not_false_eq_true,ite_true,ite_false,z,c2] <;> exact ⟨_,_,rfl⟩
  · rw [ite_eq_left c1] at h; cases h
    have c1 : ¬ (lu:Int) = 0 := by omega
    unfold Ends
    cases o <;> simp only [Y1,X1,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,eL,ne_eq,not_false_eq_true,ite_true,c1] <;> exact ⟨_,_,rfl⟩

/-- The second part of `two`. -/
def weak (f auxTerm aux : Nat) (s : St) : Option St := do
  let xx := s.xx/2
  if aux/2%2 = 1 ∧ xx%2 = 1 then
    let term ← lift f s.term
    let type ← lift f s.type
    return ⟨xx,pair auxTerm s.context,term,type⟩
  else return {s with xx := xx}

theorem end2 {f k d fa : Nat} {s s' : St} (h : weak f d fa s = some s') (l : f+1 ≤ k) (g : Gl) : Ends o k Y2 g s s' (some (fa:Int)) (some (d:Int)) := by
  unfold weak at h
  obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
  have b := bit (fa/2) (s.xx/2)
  by_cases c : fa/2%2 = 1 ∧ s.xx/2%2 = 1
  · rw [ite_eq_left c] at h
    obtain ⟨te,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ty,h2,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ρ1,s1⟩ := (gS (o:=o) h1 (by decide) l).fun
    obtain ⟨ρ2,s2⟩ := (gS (o:=o) h2 (by decide) l).fun
    have b := b.mpr c
    unfold Ends
    cases o <;> simp only [Y2,X1,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,neg4,cP,s1,s2,show ∀ p q, bop .band p q = some (band p q) from fun _ _ => rfl,ite_eq_left b] <;> exact ⟨_,_,rfl⟩
  · rw [ite_eq_right c] at h; cases h
    have b : ¬ (band ((fa/2 : Nat):Int) ((s.xx/2%2 : Nat):Int) ≠ 0) := fun h => c (b.mp h)
    unfold Ends
    cases o <;> simp only [Y2,X1,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,show ∀ p q, bop .band p q = some (band p q) from fun _ _ => rfl,ite_eq_right b] <;> exact ⟨_,_,rfl⟩

theorem two_split (f d fa c2 : Nat) (s : St) : two f d fa c2 s = if s.context ≠ c2 then some s else (appl f d fa s).bind (weak f d fa) := rfl
theorem appl_ctx {f d fa : Nat} {s s' : St} (h : appl f d fa s = some s') : s'.context = s.context := by
  unfold appl at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; rfl
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; rfl
  dsimp only at h
  split at h
  · cases h; rfl
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h; rfl

theorem endX1 {f k d fa c2 : Nat} {s s' : St} (h : two f d fa c2 s = some s') (l : f+1 ≤ k) (a : Int) : Ends o k X1 ⟨(c2:Int),a⟩ s s' (some (fa:Int)) (some (d:Int)) := by
  rw [two_split] at h
  by_cases c : s.context = c2
  · rw [ite_eq_right (by simpa using c)] at h
    obtain ⟨s1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w1,r1,e1⟩ := end1 (o:=o) h1 l ⟨(c2:Int),a⟩
    obtain ⟨w2,r2,e2⟩ := end2 (o:=o) h l ⟨r1,a⟩
    have c' : ¬ ((s.context:Int) - c2 ≠ 0) := by omega
    have G1 : get .c (mem ⟨(c2:Int),a⟩ s (some (fa:Int)) (some (d:Int))) = some (s.context:Int) := rfl
    have G2 : get .r (mem ⟨(c2:Int),a⟩ s (some (fa:Int)) (some (d:Int))) = some (c2:Int) := rfl
    unfold Ends
    cases o <;> simp only [X1_eq,ev,both,G1,G2,Option.bind_some,Option.map_some,sub_int,ite_eq_right c',e1,e2] <;> exact ⟨_,_,rfl⟩
  · rw [ite_eq_left c] at h; cases h
    have c' : (s.context:Int) - c2 ≠ 0 := by omega
    unfold Ends
    cases o <;> simp only [X1_eq,ev,both,mem,get,Option.bind_some,Option.map_some,sub_int,ite_eq_left c'] <;> exact ⟨_,_,rfl⟩

theorem endX2 {f k : Nat} {s s' : St} (h : Loader.bind f s = some s') (l : f+2 ≤ k) (g : Gl) (fa d : Option Int) : Ends o k X2 g s s' fa d := by
  unfold Loader.bind at h
  obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
  by_cases c : s.context = 0
  · rw [ite_eq_left c] at h; cases h
    have c' : (s.context:Int) = 0 := by omega
    unfold Ends
    cases o <;> simp only [X2,bodyD,mem,ev,both,get,Option.bind_some,c',ne_eq,not_true_eq_false,ite_false] <;> exact ⟨_,_,rfl⟩
  · rw [ite_eq_right c] at h
    have c' : ¬ (s.context:Int) = 0 := by omega
    have z : ((0:Nat):Int) = 0 := rfl
    have one : ¬ (1:Int) = 0 := by decide
    dsimp only at h
    by_cases c1 : s.xx/2%2 = 0
    · rw [ite_eq_left c1] at h; cases h
      unfold Ends
      cases o <;> simp only [X2,bodyD,mem,ev,both,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,c1,c',z,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true] <;> exact ⟨_,_,rfl⟩
    · have c2 : s.xx/2%2 = 1 := by omega
      rw [ite_eq_right c1] at h
      obtain ⟨A,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cx,h2,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨cx',h2',eL⟩ := cL (o:=o) h1
      obtain rfl : cx = cx' := Option.some.inj (h2.symm.trans h2')
      have eL := fun g => eL (k:=k'+1) g (by omega)
      have b := notbit s.type (s.xx/2/2)
      have pw : ∀ n : Nat, bop .shl 1 (n:Int) = some ((2^n : Nat):Int) := fun n => by have := shl_nat 1 n; rw [Nat.one_mul] at this; exact this
      have pz : ∀ n : Nat, ¬ ((2^n : Nat):Int) = 0 := fun n => by have := Nat.two_pow_pos n; omega
      have p1 : ∀ x g, fn o (k'+1) .P [1,((x:Nat):Int)] g = some (((pair 1 x : Nat):Int),g) := fun x g => cP k' 1 x g
      have p0 : ∀ x g, fn o (k'+1) .P [0,((x:Nat):Int)] g = some (((pair 0 x : Nat):Int),g) := fun x g => cP k' 0 x g
      by_cases c3 : s.type/2%2 = 0 ∨ s.xx/2/2%2 = 1
      · rw [ite_eq_left c3] at h; cases h
        have b := b.mpr c3
        unfold Ends
        cases o <;> simp only [X2,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,c2,c',n1,one,eL,cP,pw,pz,p1,
          show ∀ p q, bop .band p q = some (band p q) from fun _ _ => rfl,show ∀ p q, bop .bor p q = some (bor p q) from fun _ _ => rfl,ite_eq_left b,
          ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true] <;> exact ⟨_,_,rfl⟩
      · rw [ite_eq_right c3] at h; cases h
        have b : ¬ (bor (band (uop .bnot (s.type:Int)) 2) ((s.xx/2/2%2 : Nat):Int) ≠ 0) := fun h => c3 (b.mp h)
        unfold Ends
        cases o <;> simp only [X2,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,c2,c',n1,one,eL,cP,pw,pz,p0,
          show ∀ p q, bop .band p q = some (band p q) from fun _ _ => rfl,show ∀ p q, bop .bor p q = some (bor p q) from fun _ _ => rfl,ite_eq_right b,
          ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true] <;> exact ⟨_,_,rfl⟩

theorem endX3 {f k : Nat} {s s' : St} (h : var f s = some s') (l : f+1 ≤ k) (g : Gl) (fa d : Option Int) : Ends o k X3 g s s' fa d := by
  unfold var at h
  obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
  have b := bit (s.type/2) (s.xx/2)
  dsimp only at h
  by_cases c : s.type/2%2 = 1 ∧ s.xx/2%2 = 1
  · rw [ite_eq_left c] at h
    obtain ⟨ty,h2,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ρ1,s1⟩ := (gS (o:=o) h2 (by decide) l).fun
    have b := b.mpr c
    unfold Ends
    cases o <;> simp only [X3,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,neg4,cP,s1,show ∀ p q, bop .band p q = some (band p q) from fun _ _ => rfl,ite_eq_left b] <;> exact ⟨_,_,rfl⟩
  · rw [ite_eq_right c] at h; cases h
    have b : ¬ (band ((s.type/2 : Nat):Int) ((s.xx/2%2 : Nat):Int) ≠ 0) := fun h => c (b.mp h)
    unfold Ends
    cases o <;> simp only [X3,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,show ∀ p q, bop .band p q = some (band p q) from fun _ _ => rfl,ite_eq_right b] <;> exact ⟨_,_,rfl⟩

/-- One round of the loop after Derive (xx - 1), copied from `go`. -/
def rest (f : Nat) (s : St) (acc : Nat) : Option Nat := do
    let xx := s.xx/2
    if xx%2 = 0 then return pair (pair s.term (pair s.type (pair xx s.context))) acc
    let acc ← go f acc (.inl xx)
    let r ← left f acc
    let auxTerm ← left f r
    let r ← right f r
    let aux ← left f r
    let r ← right f r
    let xx ← left f r
    let ctx2 ← right f r
    let s ← two f auxTerm aux ctx2 {s with xx := xx}
    let s ← Loader.bind f s
    let s ← var f s
    go f acc (.inr s)
theorem go_rest (f acc : Nat) (s : St) : go (f+1) acc (.inr s) = (if s.xx = 0 then some acc else go f acc (.inl (s.xx-1))).bind (rest f s) := by
  rw [go]; split <;> rfl

/-- The while loop and Derive. -/
theorem cD (f : Nat) :
    (∀ {acc x n : Nat}, go f acc (.inl x) = some n → ∀ {k : Nat}, f+3 ≤ k → ∀ g : Gl, g.a = acc → ∃ r, fn o k .D [(x:Int)] g = some ((n:Int),⟨r,(n:Int)⟩)) ∧
    (∀ {acc n : Nat} {s : St}, go f acc (.inr s) = some n → ∀ {k m : Nat}, f+3 ≤ k → f ≤ m → ∀ (g : Gl) (fa d : Option Int), g.a = acc →
      ∃ w r, ((whileF (ev (fn o k) o condD) (ev (fn o k) o bodyD) m (mem g s fa d)).bind fun m => ev (fn o k) o retD m) = some ((n:Int),w) ∧ w.g = ⟨r,(n:Int)⟩) := by
  induction f with
  | zero =>
    constructor
    · intro _ _ _ h; rw [go] at h; cases h
    · intro _ _ _ h; rw [go] at h; cases h
  | succ f ih =>
    obtain ⟨ihD,ihW⟩ := ih
    constructor
    · intro acc x n h k l g ga
      obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      rw [go] at h
      obtain ⟨w,r,e,e'⟩ := ihW h (k:=k) (m:=k) (by omega) (by omega) g none none ga
      refine ⟨r,?_⟩
      rw [← e']
      have : fn o (k+1) .D [(x:Int)] g = ((whileF (ev (fn o k) o condD) (ev (fn o k) o bodyD) k (mem g ⟨x,0,7,14⟩ none none)).bind fun m => ev (fn o k) o retD m).map fun (p : Int × Mem) => (p.1,p.2.g) := by
        rw [Option.map_bind]; rfl
      rw [this,e]; rfl
    · intro acc n s h k m l lm g fa d ga
      obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
      rw [go_rest] at h
      obtain ⟨a1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      unfold rest at h
      dsimp only at h
      have one : ¬ (1:Int) = 0 := by decide
      have z : ((0:Nat):Int) = 0 := rfl
      -- the condition of the loop
      have C : ∃ r, ev (fn o k) o condD (mem g s fa d) = some (if s.xx/2%2 = 0 then 0 else 1,mem ⟨r,(a1:Int)⟩ {s with xx := s.xx/2} fa d) := by
        by_cases c : s.xx = 0
        · rw [ite_eq_left c] at h1; cases h1
          obtain ⟨gr,ga'⟩ := g
          cases ga
          obtain ⟨sx,sc,st,su⟩ := s
          dsimp only at c; subst c
          refine ⟨gr,?_⟩
          cases o <;> simp only [condD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,z,show bop .div 0 2 = some 0 from rfl,
            show bop .mod 0 2 = some 0 from rfl,ne_eq,not_true_eq_false,ite_false] <;> rfl
        · rw [ite_eq_right c] at h1
          obtain ⟨r,e⟩ := ihD h1 (k:=k) (by omega) g ga
          have c' : ¬ (s.xx:Int) = 0 := by omega
          have e1 : bop .sub (s.xx:Int) 1 = some ((s.xx-1 : Nat):Int) := by rw [sub_int]; congr 1; omega
          refine ⟨r,?_⟩
          rcases Nat.mod_two_eq_zero_or_one (s.xx/2) with c2|c2 <;>
          cases o <;> simp only [condD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,two_num,div2,mod2,c',ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true,c2,z,n1,e1,e,one,Nat.one_ne_zero]
      obtain ⟨r1,C⟩ := C
      by_cases c2 : s.xx/2%2 = 0
      · -- leave the loop
        rw [ite_eq_left c2] at h; cases h
        rw [ite_eq_left c2] at C
        obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
        have W : whileF (ev (fn o (k+1)) o condD) (ev (fn o (k+1)) o bodyD) (m+1) (mem g s fa d) = some (mem ⟨r1,(a1:Int)⟩ {s with xx := s.xx/2} fa d) := by
          rw [whileF,C]; simp only [Option.bind_some,ne_eq,not_true_eq_false,ite_false]
        rw [W]
        cases o <;> simp only [retD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,cP] <;> exact ⟨_,_,rfl,rfl⟩
      · rw [ite_eq_right c2] at h
        rw [ite_eq_right c2] at C
        obtain ⟨a2,h2,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨p1,h3,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨d',h4,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨p2,h5,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨fa',h6,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨p3,h7,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x',h8,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨cx,h9,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨s1,k1,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨s2,k2,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨s3,k3,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨r2,eD⟩ := ihD h2 (k:=k) (by omega) ⟨r1,(a1:Int)⟩ rfl
        obtain ⟨q1,_,e1⟩ := cL (o:=o) h3
        obtain ⟨q2,h5',e2⟩ := cL (o:=o) h4
        obtain rfl : p2 = q2 := Option.some.inj (h5.symm.trans h5')
        obtain ⟨q3,h7',e3⟩ := cL (o:=o) h6
        obtain rfl : p3 = q3 := Option.some.inj (h7.symm.trans h7')
        obtain ⟨q4,h9',e4⟩ := cL (o:=o) h8
        obtain rfl : cx = q4 := Option.some.inj (h9.symm.trans h9')
        have e1 := fun g => e1 (k:=k) g (by omega)
        have e2 := fun g => e2 (k:=k) g (by omega)
        have e3 := fun g => e3 (k:=k) g (by omega)
        have e4 := fun g => e4 (k:=k) g (by omega)
        have P : ∃ w, ev (fn o k) o pre (mem ⟨r1,(a1:Int)⟩ {s with xx := s.xx/2} fa d) = some (w,mem ⟨(cx:Int),(a2:Int)⟩ {s with xx := x'} (some (fa':Int)) (some (d':Int))) := by
          cases o <;> simp only [pre,bodyD,mem,ev,both,docall,get,put,Option.bind_some,Option.map_some,eD,e1,e2,e3,e4] <;> exact ⟨_,rfl⟩
        obtain ⟨w0,P⟩ := P
        obtain ⟨w1,g1,E1⟩ := endX1 (o:=o) k1 (k:=k) (by omega) (a2:Int)
        obtain ⟨w2,g2,E2⟩ := endX2 (o:=o) k2 (k:=k) (by omega) ⟨g1,(a2:Int)⟩ (some (fa':Int)) (some (d':Int))
        obtain ⟨w3,g3,E3⟩ := endX3 (o:=o) k3 (k:=k) (by omega) ⟨g2,(a2:Int)⟩ (some (fa':Int)) (some (d':Int))
        have B : ev (fn o k) o bodyD (mem ⟨r1,(a1:Int)⟩ {s with xx := s.xx/2} fa d) = some (w3,mem ⟨g3,(a2:Int)⟩ s3 (some (fa':Int)) (some (d':Int))) := by
          simp only [body_eq,ev,P,E1,E2,E3,Option.bind_some]
        have W : whileF (ev (fn o k) o condD) (ev (fn o k) o bodyD) (m+1) (mem g s fa d) =
            whileF (ev (fn o k) o condD) (ev (fn o k) o bodyD) m (mem ⟨g3,(a2:Int)⟩ s3 (some (fa':Int)) (some (d':Int))) := by
          rw [whileF,C]; simp only [Option.bind_some,ne_eq,one,not_false_eq_true,ite_true,B]
        rw [W]
        exact ihW h (by omega) (by omega) ⟨g3,(a2:Int)⟩ _ _ rfl

/-- If the model returns n, the C program returns n, whatever the order of evaluation. -/
theorem model_to_C {n : Nat} (h : Returns n) (o : Bool) : CReturns o (n:Int) := by
  obtain ⟨f,h⟩ := h
  unfold main at h
  obtain ⟨y1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y2,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y3,h3,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y4,h4,h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨f+3,?_⟩
  obtain ⟨r1,e1⟩ := (cD (o:=o) f).1 h1 (k:=f+3) (Nat.le_refl _) ⟨0,0⟩ rfl
  obtain ⟨r2,e2⟩ := (cD (o:=o) f).1 h2 (k:=f+3) (Nat.le_refl _) ⟨r1,(y1:Int)⟩ rfl
  obtain ⟨r3,e3⟩ := (cD (o:=o) f).1 h3 (k:=f+3) (Nat.le_refl _) ⟨r2,(y2:Int)⟩ rfl
  obtain ⟨r4,e4⟩ := (cD (o:=o) f).1 h4 (k:=f+3) (Nat.le_refl _) ⟨r3,(y3:Int)⟩ rfl
  obtain ⟨r5,e5⟩ := (cD (o:=o) f).1 h (k:=f+3) (Nat.le_refl _) ⟨r4,(y4:Int)⟩ rfl
  simp only [cmain,mainBody,ev,docall,Option.bind_some,Option.map_some,e1,e2,e3,e4,e5]
end CSource
