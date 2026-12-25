-- maxilism | CC BY 4.0
import SimA
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CSource
open Loader
variable {o : Bool}

/-- A call that returns n, keeps a and leaves some r. -/
def Gives (o : Bool) (k : Nat) (f : Fn) (xs : List Int) (n : Nat) : Prop := ∀ g : Gl, ∃ r : Int, fn o k f xs g = some ((n:Int),{g with r := r})
theorem Gives.fun {k : Nat} {f : Fn} {xs : List Int} {n : Nat} (h : Gives o k f xs n) :
    ∃ ρ : Gl → Int, ∀ g, fn o k f xs g = some ((n:Int),{g with r := ρ g}) := Classical.skolem.mp h

theorem neg4 : uop .neg ((4:Nat):Int) = -4 := rfl
theorem add2 (v : Nat) : bop .add (v:Int) 2 = some ((v+2 : Nat):Int) := rfl
theorem sub_int (p q : Int) : bop .sub p q = some (p-q) := rfl
theorem mul_int (p q : Int) : bop .mul p q = some (p*q) := rfl
theorem gt_int (p q : Int) : bop .gt p q = some (if p > q then 1 else 0) := rfl

theorem left_small {f x l : Nat} (h : left f x = some l) : 2*l ≤ x := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp h
  have := Nat.div_le_self (x/2) (2^r); omega

theorem cSA (f : Nat) :
    (∀ {v y t n : Nat} {c : Int}, run f (.inl (v,y,c,t)) = some n → c ≤ 6 → ∀ {k : Nat}, f+1 ≤ k → Gives o k .S [(v:Int),(y:Int),c,(t:Int)] n) ∧
    (∀ {y x n : Nat}, run f (.inr (y,x)) = some n → ∀ {k : Nat}, f+1 ≤ k → Gives o k .A [(y:Int),(x:Int)] n) := by
  induction f with
  | zero =>
    constructor
    · intro v y t n c h; rw [run] at h; cases h
    · intro y x n h; rw [run] at h; cases h
  | succ f ih =>
    obtain ⟨ihS,ihA⟩ := ih
    constructor
    · intro v y t n c h hc k l g
      obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      rw [run] at h
      obtain ⟨aux,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xx,h2,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xx',h2',eL⟩ := cL (o:=o) h1
      obtain rfl : xx = xx' := Option.some.inj (h2.symm.trans h2')
      have eL := fun g => eL (k:=k) g (by omega)
      split at h
      · -- application
        obtain ⟨lx,h3,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨a,h4,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rx,h5,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b,h6,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rx',_,eLx⟩ := cL (o:=o) h3
        have eLx := fun g => eLx (k:=k) g (by omega)
        have eZx := fun g => cZ (o:=o) h5 (k:=k) g (by omega)
        obtain ⟨ρ1,s1⟩ := (ihS h4 hc (k:=k) (by omega)).fun
        obtain ⟨ρ2,s2⟩ := (ihS h6 hc (k:=k) (by omega)).fun
        obtain ⟨ρ3,s3⟩ := (ihA h (k:=k) (by omega)).fun
        subst aux
        cases o <;> simp only [fn,params,paramsS,setAll,put,inits,initsS,setInits,ret,retS,ev,both,get,two_num,docall,
          Option.bind_some,Option.map_some,eL,eLx,eZx,s1,s2,s3,sub_int,Int.sub_self,ne_eq,not_true_eq_false,ite_false] <;> exact ⟨_,rfl⟩
      · split at h
        · -- star, box, variable
          have big : 6 ≤ t := by have := left_small h1; omega
          have c1 : ¬ (aux:Int) - 2 = 0 := by omega
          have c2 : (aux:Int) > 2 := by omega
          refine ⟨(xx:Int),?_⟩
          by_cases e : aux = v
          · rw [ite_eq_right (by omega)] at h; cases h; subst e
            cases o <;> simp [fn,params,paramsS,setAll,put,inits,initsS,setInits,ret,retS,ev,both,get,docall,eL,sub_int,gt_int,mul_int,c1,c2]
          · rw [ite_eq_left e] at h
            have c3 : ¬ (aux:Int) - v = 0 := by omega
            have h := Option.some.inj h
            have val : (n:Int) = t - (if (aux:Int) > v then 1 else 0)*c := by
              rw [← h]
              by_cases q : aux > v
              · have q' : (aux:Int) > v := by omega
                rw [ite_eq_left q,ite_eq_left q']; omega
              · have q' : ¬ (aux:Int) > v := by omega
                rw [ite_eq_right q,ite_eq_right q']; omega
            cases o <;> simp [fn,params,paramsS,setAll,put,inits,initsS,setInits,ret,retS,ev,both,get,docall,eL,sub_int,gt_int,mul_int,c1,c2,c3,val]
        · -- lambda, pi
          have c1 : ¬ (aux:Int) - 2 = 0 := by omega
          have c2 : ¬ (aux:Int) > 2 := by omega
          obtain ⟨lx,h3,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨a,h4,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨l',h7,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨rx,h5,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨b,h6,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          obtain ⟨rx',_,eLx⟩ := cL (o:=o) h3
          have eLx := fun g => eLx (k:=k) g (by omega)
          have eZx := fun g => cZ (o:=o) h5 (k:=k) g (by omega)
          obtain ⟨ρ1,s1⟩ := (ihS h4 hc (k:=k) (by omega)).fun
          obtain ⟨ρ2,s2⟩ := (ihS h6 hc (k:=k) (by omega)).fun
          obtain ⟨ρ3,s3⟩ := (ihS h7 (by decide) (k:=k) (by omega)).fun
          obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
          rw [fn]
          cases o <;> simp only [params,paramsS,setAll,put,inits,initsS,setInits,ret,retS,ev,both,get,two_num,docall,neg4,add2,cP,
            Option.bind_some,Option.map_some,eL,eLx,eZx,s1,s2,s3,sub_int,gt_int,c1,c2,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true] <;> exact ⟨_,rfl⟩
    · intro y x n h k l g
      obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      rw [run] at h
      obtain ⟨ly,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ry,h2,eL⟩ := cL (o:=o) h1
      have eL := fun g => eL (k:=k) g (by omega)
      split at h
      · cases h
        have c1 : ¬ (ly:Int) - 1 = 0 := by omega
        obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
        refine ⟨(ry:Int),?_⟩
        rw [fn]
        cases o <;> simp only [params,paramsA,setAll,put,inits,initsA,setInits,ret,retA,ev,both,get,docall,cP,
            Option.bind_some,Option.map_some,eL,sub_int,show ((1:Nat):Int) = 1 from rfl,c1,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true,shl_nat]
      · have c1 : (ly:Int) - 1 = 0 := by omega
        obtain ⟨ry',h2',h⟩ := Option.bind_eq_some_iff.mp h
        obtain rfl : ry = ry' := Option.some.inj (h2.symm.trans h2')
        obtain ⟨b,h3,h⟩ := Option.bind_eq_some_iff.mp h
        have eZ := fun g => cZ (o:=o) h3 (k:=k) g (by omega)
        obtain ⟨ρ1,s1⟩ := (ihS h (by decide) (k:=k) (by omega)).fun
        simp only [show ((4:Nat):Int) = 4 from rfl] at s1
        cases o <;> simp only [fn,params,paramsA,setAll,put,inits,initsA,setInits,ret,retA,ev,both,get,docall,
            Option.bind_some,Option.map_some,eL,eZ,sub_int,show ((1:Nat):Int) = 1 from rfl,show ((4:Nat):Int) = 4 from rfl,s1,c1,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true] <;>
          exact ⟨_,rfl⟩
end CSource
