-- maxilism | CC BY 4.0
import FNat

/-! Costs of the loop-free worlds, counted exactly. Excluded middle is stated for worlds. One use lowers the height by
    exactly 1, whichever side is taken, so costs along a proof are maxima over branches. The construction, the calculus and the proof method are hzyhhzy's (Free Return). -/
set_option autoImplicit false
namespace BBZ.Free
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q c h p d : Nat} {k t : Lev} {g b : Ctx} {W Y Z : World q c}
variable {f u : Nat → Nat} {e : Env q c g} {A C : Form g} {Γ Δ : Hyps g}

/-- Excluded middle for one formula costs one level. -/
theorem World.em (W : World q c) (A : Form g) (e : Env q c g) (hh : 2 ≤ W.h)
    (r : rank A < c) (sz : high g < c) (v : Wf W e) :
    ∃ Z : World q c, Incl W Z ∧ Z.h+1 = W.h ∧ (Sat A Z e ∨ Sat A.neg Z e) := by
  obtain ⟨Y,y,d,_,sv,_⟩ := W.save hh
  by_cases ban : ∃ Z : World q c, Z.h = Y.h ∧ Incl W Z ∧ Sat A Z e
  · obtain ⟨Z,hz,i,s⟩ := ban
    exact ⟨Z,i,by omega,.inl s⟩
  · exact ⟨Y,y,d,.inr (sv.neg r sz v (fun Z hz i s => ban ⟨Z,hz,i,s⟩))⟩

/-- Removing a double negation costs one level. -/
theorem World.dn (W : World q c) {A : Form g} {e : Env q c g} (s : Sat A.neg.neg W e)
    (hh : 2 ≤ W.h) (r : rank A < c) (sz : high g < c) (v : Wf W e) :
    ∃ Z : World q c, Incl W Z ∧ Z.h+1 = W.h ∧ Sat A Z e := by
  obtain ⟨Z,i,l,a|a⟩ := W.em A e hh r sz v
  · exact ⟨Z,i,l,a⟩
  · exact ((s.incl i).conflict a).elim

/-- Comprehension costs one level, once the height is above the type level. -/
theorem World.comp (W : World q c) (D : Form (k::g)) (e : Env q c g) (v : Wf W e)
    (r : rank D+5 < c) (sz : high (k::pwr k::g) < c) (hh : typeSlot (pwr k)+2 ≤ W.h) :
    ∃ (Z : World q c) (X : Nm q c (pwr k)), Incl W Z ∧ Z.h+1 = W.h ∧ GoodName Z (pwr k) X ∧
      Sat (setDef D) Z (push e X) := by
  have tp := typeSlot_pos k
  have ts : typeSlot (pwr k) = typeSlot k+1 := rfl
  obtain ⟨S,s,d,_,sv,_⟩ := W.save (by omega)
  obtain ⟨P,b,h⟩ := S.descend (h:=typeSlot (pwr k)+1) (by omega) (by omega)
  have l := s.trans b
  obtain ⟨Y,y,yh,Ytab,_,_⟩ := P.save (by omega)
  obtain ⟨Z,z',zh,Ztab,localSave,_⟩ := Y.save (by omega)
  have z := y.trans z'
  have yk : Y.h = typeSlot (pwr k) := by omega
  have zk : Z.h = typeSlot k := by omega
  rw [zk] at localSave
  have pr : mark Y k P.A.length := by
    unfold mark Home level
    rw [Ytab,cell_new,put_length,yk]
    exact ⟨Nat.lt_succ_self _,rfl,rfl⟩
  have vc := v.incl l
  have m0 := check_entry vc (D:=D) (by omega) sz (vc.incl y) pr localSave
  have mr := rank_setDef D
  have high0 : high g < c := by simp only [high] at sz;omega
  have hh0 := sv.later (b.trans z)
  obtain ⟨U,u,hu,i,ext,fix⟩ := hh0.recover (p:=rank (setDef D)) (by omega)
    (Incl.refl Z _)
  have en := m0.sub ext
  have fixed : act u e = e := by
    have e0 := v.undo (f:=id) (u:=u) high0 fix
    rwa [act_id] at e0
  rw [act_push,fixed] at en
  have gX := (pr.good D e).move (z' 0)
  rw [moveName_id] at gX
  exact ⟨U,_,i,by omega,gX.move ext,en⟩

theorem GoodName.incl' {a : Nm q c k} (ga : GoodName W k a) (i : Incl W Y) : GoodName Y k a := by
  have t := ga.move (i 0)
  rwa [moveName_id] at t

theorem sat_nn (s : Sat A W e) : Sat A.neg.neg W e := by
  intro Y f m t
  exact t.conflict (s.sub (m.weaken (by simp only [rank]; omega)))

/-- A member of a comprehended set satisfies its definition: no cost. -/
theorem setDef_in {D : Form (k::g)} {X : Nm q c (pwr k)} {a : Nm q c k}
    (s : Sat (setDef D) W (push e X)) (ga : GoodName W k a) (m : Bel W k X a)
    (no : Sat D.neg W (push e a)) : False := by
  refine s.conflict (A:=.ex k (.neg _)) ⟨a,ga,?_⟩
  intro Y f x i
  have m' : Sat (atom k g) W (push (push e X) a) := m
  have n' : Sat (body D).neg W (push (push e X) a) := (sat_keep D.neg a X).mpr no
  refine Sat.conflict (A:=.conj (atom k g) (body D).neg) i.1 ⟨m'.sub (x.weaken (Nat.zero_le _)),?_⟩
  exact n'.sub (x.weaken (by simp only [body,Form.iffF,Form.imp,rank,rank_ren]; omega))

theorem setDef_out {D : Form (k::g)} {X : Nm q c (pwr k)} {a : Nm q c k}
    (s : Sat (setDef D) W (push e X)) (ga : GoodName W k a) (t : Sat D W (push e a))
    (no : Sat (atom k g).neg W (push (push e X) a)) : False := by
  refine s.conflict (A:=.ex k (.neg _)) ⟨a,ga,?_⟩
  intro Y f x i
  have t' : Sat (body D) W (push (push e X) a) := (sat_keep D a X).mpr t
  refine Sat.conflict (A:=.conj (body D) (atom k g).neg) i.2 ⟨?_,?_⟩
  · exact t'.sub (x.weaken (by simp only [body,Form.iffF,Form.imp,rank,rank_ren]; omega))
  · exact no.sub (x.weaken (by simp only [atom,Form.iffF,Form.imp,rank,rank_ren]; omega))

/-! ### Numbers in N, as facts about worlds -/
/-- `N W a`: the number a lies in every progressive set, seen from W. -/
def N (W : World q c) (a : Nat) : Prop := Sat (isN (g:=[n]) .z) W (en (nilEnv q c) a)
/-- `M W a`: the negation of N, which is stronger than "not N". -/
def M (W : World q c) (a : Nat) : Prop := Sat (.neg (isN (g:=[n]) .z)) W (en (nilEnv q c) a)

def only (x : VN g) : Ren [n] g
  | _, .z => x
theorem pull_only (x : VN g) (e : Env q c g) : pull (only x) e = en (nilEnv q c) (e x) := by
  funext k v
  cases v with
  | z => rfl
  | s j => cases j
theorem sat_isN (x : VN g) : Sat (isN x) W e ↔ N W (e x) := by
  have h := sat_ren (only x) (isN (g:=[n]) .z) W e
  rw [pull_only] at h
  exact h
theorem sat_nisN (x : VN g) : Sat (.neg (isN x)) W e ↔ M W (e x) := by
  have h := sat_ren (only x) (.neg (isN (g:=[n]) .z)) W e
  rw [pull_only] at h
  exact h
theorem N.incl {a : Nat} (s : N W a) (i : Incl W Y) : N Y a := Sat.incl (A:=isN (g:=[n]) .z) s i
theorem M.incl {a : Nat} (s : M W a) (i : Incl W Y) : M Y a := Sat.incl (A:=.neg (isN (g:=[n]) .z)) s i
theorem M.no {a : Nat} (s : M W a) (t : N W a) : False := Sat.conflict (A:=isN (g:=[n]) .z) s t

theorem en_wf {a : Nat} (l : a ≤ W.x) : Wf W (en (nilEnv q c) a) :=
  (nil_wf W).push (k:=n) (v:=(a:Nat)) l
theorem rank_isN (x : VN g) : rank (isN x) = 3 := rfl

theorem World.emN (W : World q c) {a : Nat} (l : a ≤ W.x) (hc : 10 < c) (hh : 2 ≤ W.h) :
    ∃ Z : World q c, Incl W Z ∧ Z.h+1 = W.h ∧ (N Z a ∨ M Z a) :=
  W.em (isN (g:=[n]) .z) (en (nilEnv q c) a) hh (by rw [rank_isN]; omega)
    (by simp only [high,typeSlot]; omega) (en_wf l)

theorem out_all {a : Nat} (s : M W a) (l : a ≤ W.x) (hc : 10 < c) (hh : 2 ≤ W.h) :
    ∃ (Z : World q c) (X : Nm q c (pwr n)), Incl W Z ∧ Z.h+1 = W.h ∧ GoodName Z (pwr n) X ∧
      Sat (progF (g:=[pwr n,n]) .z) Z (push (en (nilEnv q c) a) X) ∧
      Sat (.neg (.mem (g:=[pwr n,n]) .z (.s .z))) Z (push (en (nilEnv q c) a) X) := by
  obtain ⟨Z,i,l,X,g,p,m⟩ := W.dn (A:=.ex (pwr n) (.conj (progF .z) (.neg (.mem .z (.s .z))))) s hh
    (by simp only [rank,progF,zeroIn,stepIn,zeroF,succF]; omega)
    (by simp only [high,typeSlot]; omega) (en_wf l)
  exact ⟨Z,X,i,l,g,p,m⟩

/-- 0 is in N: cost 1. -/
theorem natZero (s : M W 0) (hc : 10 < c) (hh : 2 ≤ W.h) : False := by
  obtain ⟨Z,X,i,l,g,p,m⟩ := out_all s (Nat.zero_le _) hc hh
  exact Sat.conflict (A:=.ex n (.conj (zeroF .z) (.neg (.mem (.s .z) .z)))) p.1
    ⟨(0:Nat),Nat.zero_le _,rfl,m⟩

/-- N is closed under successor: cost 2. -/
theorem natSucc {a : Nat} (t : N W a) (s : M W (a+1)) (l : a+1 ≤ W.x) (hc : 10 < c)
    (hh : 3 ≤ W.h) : False := by
  obtain ⟨Z,X,i,lz,g,p,m⟩ := out_all s l hc (by omega)
  have lx := i.le
  have ga : GoodName Z n (a:Nat) := show a ≤ Z.x by omega
  have gs : GoodName Z n ((a+1:Nat):Nat) := show a+1 ≤ Z.x by omega
  have wf : Wf Z (push (en (nilEnv q c) a) X) := Wf.push (en_wf (by omega)) g
  obtain ⟨Y,j,ly,r|r⟩ := Z.em (.mem (g:=[pwr n,n]) .z (.s .z)) (push (en (nilEnv q c) a) X) (by omega)
    (by simp only [rank]; omega) (by simp only [high,typeSlot]; omega) wf
  · refine Sat.conflict (A:=.ex n (.ex n (.conj (succF (.s .z) .z)
      (.conj (.mem (.s (.s .z)) (.s .z)) (.neg (.mem (.s (.s .z)) .z)))))) (p.2.incl j) ?_
    exact ⟨(a:Nat),ga.incl' j,((a+1:Nat):Nat),gs.incl' j,rfl,r,m.incl j⟩
  · exact Sat.conflict (A:=.ex (pwr n) (.conj (progF .z) (.neg (.mem .z (.s .z)))))
      ((t.incl i).incl j) ⟨X,g.incl' j,Sat.incl p j,r⟩
end
end BBZ.Free
