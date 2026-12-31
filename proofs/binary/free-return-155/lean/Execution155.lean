-- maxilism | CC BY 4.0 for original contributions
import Evaluator155
import Head
set_option autoImplicit false
namespace FreeReturn
open BBZ.Head (E Cl)

/-! ### Terms, environments and stacks as trees -/
/-- `11100 P Q`, `1100 P`, `(10)^j 100`. -/
def tt : E → Tr
  | .var j => vt j
  | .lam p => .n (.n .z .z) (tt p)
  | .ap p q => .n (.n (.n .z .z) (tt p)) (tt q)
mutual
/-- A stack entry: `0` for a marker, `1 term env` for a closure. -/
def ent : Cl → Tr
  | .mark => .z
  | .close t e => .n (tt t) (env e)
/-- An environment is `0` or `1 rest entry`. The entry of index 0 comes last. -/
def env : List Cl → Tr
  | [] => .z
  | x::e => .n (env e) (ent x)
end
def ents : List Cl → List Bool
  | [] => []
  | x::s => code (ent x) ++ ents s
/-- The tape after s: k lazy markers, then blanks. -/
def rest (s : List Cl) (k : Nat) : List Bool := ents s ++ List.replicate k false
def word (t : E) (e s : List Cl) (k : Nat) : List Bool :=
  code (tt t) ++ (code (env e) ++ rest s k)
/-- The machine configuration: D0 at a term, or the skipping loop D1 after a marker. -/
def conf : Cl → List Cl → Nat → Cfg
  | .mark, s, k => K (rest s k)
  | .close t e, s, k => D (word t e s k)

theorem tt_node (t : E) : ∃ a b, tt t = .n a b := by
  cases t with
  | var j => cases j <;> exact ⟨_,_,rfl⟩
  | lam p => exact ⟨_,_,rfl⟩
  | ap p q => exact ⟨_,_,rfl⟩
theorem rest_Z0 (s : List Cl) (k : Nat) : Z0 (rest s k) := by
  induction s with
  | nil =>
    cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨List.replicate k false, by simp [rest,ents,← List.replicate_succ']⟩
  | cons x s ih =>
    have := ih.app _ (Z0.cd (ent x))
    simpa [rest,ents] using this
theorem rest_more (s : List Cl) (k j : Nat) :
    rest s k ++ List.replicate j false = rest s (k+j) := by
  simp [rest,List.append_assoc,List.replicate_append_replicate]
theorem rest_cons (x : Cl) (s : List Cl) (k : Nat) : rest (x::s) k = code (ent x) ++ rest s k := by
  simp [rest,ents]

/-! ### Each transition, on typed configurations -/
theorem ap_conf (p q : E) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.ap p q) e) s k) (conf (.close p e) (.close q e :: s) (k+2)) := by
  obtain ⟨p₁,p₂,hp⟩ := tt_node p
  obtain ⟨q₁,q₂,hq⟩ := tt_node q
  have h := app_step p₁ p₂ q₁ q₂ (env e) (rest_Z0 s k)
  rw [show [false,false] = List.replicate 2 false from rfl, rest_more, ← hp, ← hq] at h
  simp only [conf,word,rest_cons,tt,ent,code_n,code_z,List.cons_append,List.nil_append,
    List.append_assoc] at h ⊢
  exact h
theorem lam_conf (p : E) (x : Cl) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.lam p) e) (x::s) k) (conf (.close p (x::e)) s k) := by
  obtain ⟨p₁,p₂,hp⟩ := tt_node p
  have h := lam_step p₁ p₂ (code (env e) ++ rest (x::s) k)
  rw [← hp] at h
  simp only [conf,word,rest_cons,tt,env,code_n,code_z,List.cons_append,List.nil_append,
    List.append_assoc] at h ⊢
  exact h
theorem miss_conf (j : Nat) (x : Cl) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.var (j+1)) (x::e)) s k)
      (conf (.close (.var j) e) s (k + ((code (ent x)).length+1))) := by
  have h := next_step j (env e) (ent x) (rest_Z0 s k)
  rw [rest_more] at h
  simp only [conf,word,tt,env,code_n (env e) (ent x),List.cons_append,List.append_assoc] at h ⊢
  exact h
/-- A marker or closure is entered: a marker leads to D1, a closure to D0 at its term. -/
theorem enter (x : Cl) (s : List Cl) (k : Nat) : Later (K (rest (x::s) k)) (conf x s k) := by
  rw [rest_cons]
  cases x with
  | mark => exact more_step _
  | close t e =>
    have h := enter_step (word t e s k)
    simp only [ent,code_n,List.cons_append,List.append_assoc,conf,word] at h ⊢
    exact h
theorem hit_conf (x : Cl) (e s : List Cl) (k : Nat) :
    Later (conf (.close (.var 0) (x::e)) s k) (conf x s (k + ((code (env e)).length+1))) := by
  have h := hit_step (env e) (ent x) (rest_Z0 s k)
  rw [rest_more] at h
  have h' : Later (conf (.close (.var 0) (x::e)) s k)
      (D (false :: rest (x::s) (k + ((code (env e)).length+1)))) := by
    simp only [conf,word,tt,env,code_n (env e) (ent x),rest_cons,List.cons_append,List.append_assoc] at h ⊢
    exact h
  exact (h'.t (skip_step _).s).t (enter _ _ _).s

/-! ### Halting -/
/-- From c the table halts, after at least m transitions. -/
def Halts (m : Nat) (c : Cfg) : Prop := ∃ n, m ≤ n ∧ ∃ d, Runs n c d ∧ d.q = 155
theorem Many.halts {k m : Nat} {a b : Cfg} (h : Many k a b) (g : Halts m b) : Halts (k+m) a := by
  obtain ⟨x,hx,r⟩ := h
  obtain ⟨n,hn,d,r',e⟩ := g
  exact ⟨x+n, Nat.add_le_add hx hn, d, r.trans r', e⟩
theorem Halts.weaken {m j : Nat} {a : Cfg} (h : Halts m a) (le : j ≤ m) : Halts j a := by
  obtain ⟨n,hn,g⟩ := h
  exact ⟨n, Nat.le_trans le hn, g⟩

/-- Soundness of the literal table for the environment machine: a run with d successor
    markers is executed, halts, and takes more than d transitions, whatever number k of
    lazy markers follows the stack. -/
theorem drive {x : Cl} {s : List Cl} {d : Nat} (h : BBZ.Head.Runs x s d) :
    ∀ k, Halts (d+1) (conf x s k) := by
  induction h with
  | zero =>
    intro k
    obtain ⟨c,⟨n,hn,r⟩,e⟩ := halt_step k
    exact ⟨n,hn,c,by simpa [conf,rest,ents] using r,e⟩
  | next _ ih => intro k; exact ((enter _ _ k).halts (ih k)).weaken (by omega)
  | hit _ ih => intro k; exact ((hit_conf _ _ _ k).halts (ih _)).weaken (by omega)
  | miss _ ih => intro k; exact ((miss_conf _ _ _ _ k).halts (ih _)).weaken (by omega)
  | lam _ ih => intro k; exact ((lam_conf _ _ _ _ k).halts (ih _)).weaken (by omega)
  | ap _ ih => intro k; exact ((ap_conf _ _ _ _ k).halts (ih _)).weaken (by omega)

/-- The word of a term with the empty environment and no markers. -/
def start (t : E) : List Bool := code (tt t) ++ [false]
/-- The first application creates two lazy markers. They serve as successor and zero. -/
theorem start_ap (p q : E) :
    Later (D (start (.ap p q))) (conf (.close p []) [.close q [],.mark,.mark] 0) := by
  have h := ap_conf p q [] [] 0
  simpa [start,conf,word,rest,ents,env,ent,code_z] using h
/-- The literal table on an application that yields d markers. -/
theorem start_halts {p q : E} {d : Nat} (h : BBZ.Head.Runs (.close (.ap p q) []) [.mark,.mark] d) :
    Halts (d+2) (D (start (.ap p q))) := by
  cases h with
  | ap h => exact ((start_ap p q).halts (drive h 0)).weaken (by omega)
end FreeReturn
#print axioms FreeReturn.drive
#print axioms FreeReturn.start_halts
