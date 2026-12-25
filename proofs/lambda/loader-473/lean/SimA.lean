-- maxilism | CC BY 4.0
import CSource
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
namespace CSource
open Loader
variable {o : Bool}

theorem two_num : ((2:Nat):Int) = 2 := rfl
theorem div2 (x : Nat) : bop .div (x:Int) 2 = some ((x/2 : Nat):Int) := by
  simp only [bop]; rw [ite_eq_left (by decide)]; congr 1
theorem mod2 (x : Nat) : bop .mod (x:Int) 2 = some ((x%2 : Nat):Int) := by
  simp only [bop]; rw [ite_eq_left (by decide)]; congr 1; omega
theorem shl_nat (p q : Nat) : bop .shl (p:Int) (q:Int) = some ((p*2^q : Nat):Int) := by
  simp only [bop]; rw [ite_eq_left (by omega)]; congr 1
theorem shr_nat (p q : Nat) : bop .shr (p:Int) (q:Int) = some ((p/2^q : Nat):Int) := by
  simp only [bop]; rw [ite_eq_left (by omega)]; congr 1

theorem cP (k y x : Nat) (g : Gl) : fn o (k+1) .P [(y:Int),(x:Int)] g = some (((pair y x : Nat):Int),g) := by
  have e : (y:Int) - (-(y:Int)-1) = ((2*y+1 : Nat):Int) := by omega
  cases o <;> simp only [fn,params,paramsP,setAll,put,inits,initsP,setInits,ret,retP,ev,both,get,uop,Option.bind_some,Option.map_some,e,
    show bop .sub (y:Int) (-(y:Int)-1) = some ((y:Int) - (-(y:Int)-1)) from rfl,shl_nat] <;> rfl

theorem cZ {f x r : Nat} (h : right f x = some r) : ∀ {k : Nat} (g : Gl), f ≤ k → fn o k .Z [(x:Int)] g = some ((r:Int),{g with r := (r:Int)}) := by
  induction f generalizing x r with
  | zero => cases h
  | succ f ih =>
    intro k g l
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
    rw [right] at h
    by_cases c : x%2 = 1
    · rw [ite_eq_left c] at h; cases h
      cases o <;> simp [fn,params,paramsZ,setAll,put,inits,initsZ,setInits,ret,retZ,ev,both,get,mod2,c]
    · rw [ite_eq_right c] at h
      obtain ⟨m,h1,rfl⟩ := Option.map_eq_some_iff.mp h
      have c0 : x%2 = 0 := by omega
      have e := ih h1 (k:=k) g (by omega)
      cases o <;> simp only [fn,params,paramsZ,setAll,put,inits,initsZ,setInits,ret,retZ,ev,both,get,two_num,mod2,div2,docall,c0,e,
        Option.bind_some,Option.map_some,show bop .add ((1:Nat):Int) (m:Int) = some (((1+m : Nat)):Int) from rfl] <;> rfl

theorem cL {f x l : Nat} (h : left f x = some l) : ∃ r, right f x = some r ∧
    ∀ {k : Nat} (g : Gl), f < k → fn o k .L [(x:Int)] g = some ((l:Int),{g with r := (r:Int)}) := by
  obtain ⟨r,h1,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨r,h1,fun {k} g l => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
  have e := cZ (o:=o) h1 (k:=k) g (by omega)
  cases o <;> simp only [fn,params,paramsL,setAll,put,inits,initsL,setInits,ret,retL,ev,both,get,two_num,div2,docall,e,
    Option.bind_some,Option.map_some,shr_nat]
end CSource
