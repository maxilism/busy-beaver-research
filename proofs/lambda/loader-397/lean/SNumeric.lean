-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import SComprehension

/- Guarded induction and numerical bounds. Adapted from KWorld and KNat. -/
/- Adapted to scheduler worlds. Free Return and proof method by hzyhhzy. -/
set_option autoImplicit false
namespace BBZ.DOne.Sched
open FiniteTypes FiniteTypes.Lev
open BBZ.Free (typeSlot typeSlot_pos high rank rank_ren isN progF isN_ren depth zeroIn stepIn)
variable {q : Arena} {c h p d : Nat} {k t : Lev} {g b : Ctx} {W Y Z : World q c}
variable {f u : Nat → Nat} {e : Env q c g} {A C : Form g} {Γ Δ : Hyps g}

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
theorem num_in {D : Form (n::g)} {X : Nm q c (pwr n)} (a : Nat)
    (s : Sat (setDef D) W (push e X)) (ga : a ≤ W.x) (m : Sat (atom n g) W (en (push e X) a))
    (no : Sat D.neg W (en e a)) : False := setDef_in (k:=n) (a:=(a:Nat)) s ga m no
theorem num_out {D : Form (n::g)} {X : Nm q c (pwr n)} (a : Nat)
    (s : Sat (setDef D) W (push e X)) (ga : a ≤ W.x) (t : Sat D W (en e a))
    (no : Sat (atom n g).neg W (en (push e X) a)) : False := setDef_out (k:=n) (a:=(a:Nat)) s ga t no

/-- `Bad` is any persistent reason why A fails. `dec` decides A at cost 1. -/
theorem World.ind (W : World q c) (A : Form (n::g)) (e : Env q c g) (wf : Wf W e) (lo : FiniteTypes.Low 3 A) {a : Nat}
    (ax : a ≤ W.x) (hN : N W a) (Bad : World q c → Nat → Prop)
    (pers : ∀ {Z Y : World q c} {i : Nat}, Bad Z i → Incl Z Y → Bad Y i)
    (toNeg : ∀ (Z : World q c) i, Bad Z i → Sat A.neg Z (en e i))
    (dec : ∀ (Z : World q c) (i : Nat), Incl W Z → i ≤ Z.x → 2 ≤ Z.h →
      ∃ Y : World q c, Incl Z Y ∧ Y.h+1 = Z.h ∧ (Sat A Y (en e i) ∨ Bad Y i))
    (last : ∀ Z : World q c, Incl W Z → Sat A.neg Z (en e a))
    (lb ls : Nat)
    (base : ∀ Z : World q c, Incl W Z → lb < Z.h → Bad Z 0 → False)
    (step : ∀ (Z : World q c) (i : Nat), Incl W Z → ls < Z.h → i+1 ≤ Z.x →
      Sat A Z (en e i) → Bad Z (i+1) → False)
    (hc : 10 < c) (r : rank A+5 < c) (sz : high g < c)
    (h0 : 5 < W.h) (h1 : lb+3 < W.h) (h2 : ls+5 < W.h) : False := by
  have hw : high (pwr n::g) < c := by simp only [high,typeSlot]; omega
  have hw' : high (n::pwr n::g) < c := by simp only [high,typeSlot]; omega
  obtain ⟨Z1,X,i1,l1,gX,sd⟩ := W.comp A e wf lo r hw' (by simp only [typeSlot]; omega)
  have w1 : Wf Z1 (push e X) := (wf.incl i1).push gX
  -- 0 is in X
  obtain ⟨Z2,i2,l2,s2|s2⟩ := Z1.em (.ex n (.conj (zeroF .z) (.neg (.mem (.s .z) .z)))) (push e X)
    (by omega) (by simp only [rank,zeroF]; omega) hw w1
  · obtain ⟨v,gv,v0,nm⟩ := s2
    have v0' : v = (0:Nat) := v0
    subst v0'
    have j2 := i1.trans i2
    obtain ⟨Z3,i3,l3,s3|s3⟩ := dec Z2 0 j2 (Nat.zero_le _) (by omega)
    · exact num_out 0 (sd.incl (i2.trans i3)) (Nat.zero_le _) s3 (nm.incl i3)
    · exact base Z3 (j2.trans i3) (by omega) s3
  -- X is closed under successor
  have j2 := i1.trans i2
  obtain ⟨Z3,i3,l3,s3|s3⟩ := Z2.em (.ex n (.ex n (.conj (succF (.s .z) .z)
      (.conj (.mem (.s (.s .z)) (.s .z)) (.neg (.mem (.s (.s .z)) .z)))))) (push e X)
    (by omega) (by simp only [rank,succF]; omega) hw (w1.incl i2)
  · obtain ⟨v,gv,w,gw,vw,m,nm⟩ := s3
    change Nat at v w
    change v ≤ Z3.x at gv
    change w ≤ Z3.x at gw
    have vw' : w = v+1 := vw
    subst vw'
    have j3 := j2.trans i3
    have d3 := sd.incl (i2.trans i3)
    obtain ⟨Z4,i4,l4,s4|s4⟩ := dec Z3 (v+1) j3 gw (by omega)
    · exact num_out (v+1) (d3.incl i4) (Nat.le_trans gw i4.le) s4 (nm.incl i4)
    · obtain ⟨Z5,i5,l5,s5|s5⟩ := dec Z4 v (j3.trans i4) (Nat.le_trans gv i4.le) (by omega)
      · exact step Z5 v ((j3.trans i4).trans i5) (by omega) (Nat.le_trans gw (i4.trans i5).le) s5 (pers s4 i5)
      · exact num_in v (d3.incl (i4.trans i5)) (Nat.le_trans gv (i4.trans i5).le)
          (Sat.incl (A:=atom n g) m (i4.trans i5)) (toNeg _ _ s5)
  -- a is in X
  have j3 := j2.trans i3
  have la := (j3).le
  obtain ⟨Z4,i4,l4,s4|s4⟩ := Z3.em (atom n g) (en (push e X) a) (by omega)
    (by simp only [atom,rank]; omega) hw' ((w1.incl (i2.trans i3)).push (k:=n) (Nat.le_trans ax la))
  · have j4 := j3.trans i4
    exact num_in a (sd.incl (i2.trans (i3.trans i4))) (Nat.le_trans ax j4.le) s4 (last _ j4)
  · have j4 := j3.trans i4
    exact Sat.conflict (A:=.ex (pwr n) (.conj (progF .z) (.neg (.mem .z (.s .z))))) (hN.incl j4)
      ⟨X,gX.incl' (i2.trans (i3.trans i4)),⟨s2.incl (i3.trans i4),s3.incl i4⟩,s4⟩

/-- Every b ≤ φ(a) is in N. `base` needs height above lb, `step` above ls. -/
theorem natBd (φ : Nat → Nat) {a b : Nat} (hN : N W a) (ax : a ≤ W.x) (bx : b ≤ W.x) (hb : b ≤ φ a)
    (s : M W b) (lb ls : Nat)
    (base : ∀ Z : World q c, Incl W Z → lb < Z.h → ∀ b, b ≤ Z.x → b ≤ φ 0 → M Z b → False)
    (step : ∀ Z : World q c, Incl W Z → ls < Z.h → ∀ i b, i+1 ≤ Z.x → b ≤ Z.x → b ≤ φ (i+1) → M Z b →
      (∀ Y : World q c, Incl Z Y → ∀ b, b ≤ Y.x → b ≤ φ i → M Y b → False) → False)
    (hc : 10 < c) (h0 : 5 < W.h) (h1 : lb+3 < W.h) (h2 : ls+5 < W.h) : False := by
  let E : Form [n] := .ex n (.conj (.ar fun v => v .z ≤ φ (v (.s .z))) (.neg (isN .z)))
  have rE : rank E = 4 := rfl
  have mk : ∀ {Z : World q c} {i b : Nat}, b ≤ Z.x → b ≤ φ i → M Z b → Sat E Z (en (nilEnv q c) i) := by
    intro Z i b bx le m
    exact ⟨(b:Nat),bx,le,(sat_nisN (g:=[n,n]) .z).mpr m⟩
  have un : ∀ {Z : World q c} {i : Nat}, Sat E Z (en (nilEnv q c) i) → ∃ b, b ≤ Z.x ∧ b ≤ φ i ∧ M Z b := by
    rintro Z i ⟨b,bx,le,m⟩
    exact ⟨b,bx,le,(sat_nisN (g:=[n,n]) (e:=en (en (nilEnv q c) i) b) .z).mp m⟩
  refine W.ind E.neg (nilEnv q c) (nil_wf W) (.here _ (by decide)) ax hN (fun Z i => Sat E Z (en (nilEnv q c) i))
    (fun s i => s.incl i) (fun _ _ s => sat_nn s) ?_ (fun Z i => sat_nn ((mk bx hb s).incl i)) lb ls ?_ ?_
    hc (by simp only [rank] at rE ⊢; omega) (by simp only [high]; omega) h0 h1 h2
  · intro Z i _ ix hh
    obtain ⟨Y,y,l,s|s⟩ := Z.em E (en (nilEnv q c) i) hh (by omega)
      (by simp only [high,typeSlot]; omega) (en_wf ix)
    · exact ⟨Y,y,l,.inr s⟩
    · exact ⟨Y,y,l,.inl s⟩
  · intro Z i hh s
    obtain ⟨b,bx,le,m⟩ := un s
    exact base Z i hh b bx le m
  · intro Z i inc hh ix no s
    obtain ⟨b,bx,le,m⟩ := un s
    exact step Z inc hh i b ix bx le m (fun Y y b bx le m => (no.incl y).conflict (mk bx le m))

/-- cost 8 -/
theorem natLe {a b : Nat} (hN : N W a) (ax : a ≤ W.x) (hb : b ≤ a) (s : M W b)
    (hc : 10 < c) (hh : 8 < W.h) : False := by
  refine natBd (fun i => i) hN ax (Nat.le_trans hb ax) hb s 1 3 ?_ ?_ hc (by omega) (by omega) (by omega)
  · intro Z _ hh b _ le m
    obtain rfl := Nat.le_zero.mp le
    exact natZero m hc hh
  · intro Z _ hh i b ix bx le m no
    by_cases l : b ≤ i
    · exact no Z (.refl _) b bx l m
    obtain rfl : b = i+1 := by omega
    obtain ⟨Y,y,ly,t|t⟩ := Z.emN (a:=i) (by omega) hc (by omega)
    · exact natSucc t (m.incl y) (Nat.le_trans ix y.le) hc (by omega)
    · exact no Y y i (Nat.le_trans (by omega) y.le) (Nat.le_refl _) t

/-- cost 11 -/
theorem natAdd {a a' b : Nat} (hN : N W a) (hN' : N W a') (ax : a ≤ W.x) (ax' : a' ≤ W.x)
    (bx : b ≤ W.x) (hb : b ≤ a+a') (s : M W b) (hc : 10 < c) (hh : 11 < W.h) : False := by
  refine natBd (fun i => a+i) hN' ax' bx hb s 8 3 ?_ ?_ hc (by omega) (by omega) (by omega)
  · intro Z i hh b _ le m
    exact natLe (hN.incl i) (Nat.le_trans ax i.le) le m hc hh
  · intro Z _ hh i b ix bx le m no
    by_cases l : b ≤ a+i
    · exact no Z (.refl _) b bx l m
    obtain rfl : b = a+i+1 := by omega
    obtain ⟨Y,y,ly,t|t⟩ := Z.emN (a:=a+i) (by omega) hc (by omega)
    · exact natSucc t (m.incl y) (Nat.le_trans bx y.le) hc (by omega)
    · exact no Y y _ (Nat.le_trans (by omega) y.le) (Nat.le_refl _) t

/-- cost 18 -/
theorem natExp {a b : Nat} (hN : N W a) (ax : a ≤ W.x) (bx : b ≤ W.x) (hb : b ≤ 2^a) (s : M W b)
    (hc : 10 < c) (hh : 18 < W.h) : False := by
  refine natBd (fun i => 2^i) hN ax bx hb s 3 13 ?_ ?_ hc (by omega) (by omega) (by omega)
  · intro Z i hh b bx le m
    have le' : b ≤ 1 := le
    by_cases l : b = 0
    · subst l; exact natZero m hc (by omega)
    obtain rfl : b = 0+1 := by omega
    obtain ⟨Y,y,ly,t|t⟩ := Z.emN (a:=0) (by omega) hc (by omega)
    · exact natSucc t (m.incl y) (Nat.le_trans bx y.le) hc (by omega)
    · exact natZero t hc (by omega)
  · intro Z _ hh i b _ bx le m no
    have le' : b ≤ 2^i*2 := by rw [←Nat.pow_succ]; exact le
    obtain ⟨Y,y,ly,t|t⟩ := Z.emN (a:=b/2) (by omega) hc (by omega)
    · have xy := y.le
      obtain ⟨X,x,lx,r|r⟩ := Y.emN (a:=b-b/2) (by omega) hc (by omega)
      · have xx := x.le
        exact natAdd (t.incl x) r (by omega) (by omega) (by omega) (by omega) (m.incl (y.trans x))
          hc (by omega)
      · have xx := x.le
        exact no X (y.trans x) (b-b/2) (by omega) (show _ ≤ 2^i by omega) r
    · have xy := y.le
      exact no Y y (b/2) (by omega) (show _ ≤ 2^i by omega) t

/-- N is closed under every bound of the calculus. Cost: 18 + depth. -/
theorem natCap (r : Cap g) (v : VN g → Nat) {W : World q c} {b : Nat} (hN : ∀ x, N W (v x)) (hv : ∀ x, v x ≤ W.x)
    (bx : b ≤ W.x) (hb : b ≤ r.val v) (s : M W b) (hc : 10 < c) (hh : 18 + depth r < W.h) : False := by
  have grow : ∀ (z : Nat) (W : World q c) (b : Nat), z ≤ b → b ≤ 2^z → b ≤ W.x → M W b → 19 < W.h →
      (∀ Y : World q c, Incl W Y → Y.h+1 = W.h → M Y z → False) → False := by
    intro z W b zb bz bx m hh no
    obtain ⟨Y,y,ly,t|t⟩ := W.emN (a:=z) (by omega) hc (by omega)
    · have xy := y.le
      exact natExp t (by omega) (by omega) bz (m.incl y) hc (by omega)
    · exact no Y y ly t
  have low : ∀ (a : Cap g) (W : World q c) (b : Nat), b ≤ 2^(a.val v) → b ≤ W.x → M W b →
      18+(depth a+1) < W.h →
      (∀ Y : World q c, Incl W Y → 18+depth a < Y.h → ∀ z, z ≤ Y.x → z ≤ a.val v → M Y z → False) → False := by
    intro a W b hb bx m hh ih
    refine grow (min (a.val v) b) W b (Nat.min_le_right _ _) ?_ bx m (by omega) ?_
    · rcases Nat.le_total (a.val v) b with l|l
      · rw [Nat.min_eq_left l]; exact hb
      · rw [Nat.min_eq_right l]; exact Nat.le_of_lt Nat.lt_two_pow_self
    · intro Y y ly t
      exact ih Y y (by omega) _ (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans bx y.le))
        (Nat.min_le_left _ _) t
  induction r generalizing W b with
  | zero =>
    obtain rfl := Nat.le_zero.mp hb
    exact natZero s hc (by omega)
  | var i => exact natLe (hN i) (hv i) hb s hc (by omega)
  | more a ih =>
    refine low a W b (Nat.le_trans hb Nat.lt_two_pow_self) bx s hh ?_
    exact fun Y y hy z zx le m => ih (fun x => (hN x).incl y) (fun x => Nat.le_trans (hv x) y.le) zx le m hy
  | exp a ih =>
    refine low a W b hb bx s hh ?_
    exact fun Y y hy z zx le m => ih (fun x => (hN x).incl y) (fun x => Nat.le_trans (hv x) y.le) zx le m hy
  | join a a' ia ib =>
    simp only [depth] at hh
    rcases Nat.le_total (a.val v) (a'.val v) with l|l
    · exact ib hN hv bx (by simp only [Cap.val] at hb; omega) s (by omega)
    · exact ia hN hv bx (by simp only [Cap.val] at hb; omega) s (by omega)

/-- Reaching a world whose budget covers the bound. Cost: depth, `join` included. -/
theorem payMax (r : Cap g) (v : VN g → Nat) (W : World q c) (hv : ∀ x, v x ≤ W.x) (hh : depth r < W.h) :
    ∃ Y : World q c, Incl W Y ∧ Y.h + depth r = W.h ∧ r.val v ≤ Y.x := by
  have go : ∀ j (W : World q c), j < W.h → ∃ Y : World q c, Incl W Y ∧ Y.h+j = W.h ∧
      ∀ r : Cap g, depth r ≤ j → (∀ x, v x ≤ W.x) → r.val v ≤ Y.x := by
    intro j
    induction j with
    | zero =>
      intro W _
      refine ⟨W,.refl _,rfl,?_⟩
      intro r hr hv
      induction r with
      | zero => exact Nat.zero_le _
      | var x => exact hv x
      | more a => simp only [depth] at hr; omega
      | exp a => simp only [depth] at hr; omega
      | join a b ia ib =>
        simp only [depth] at hr
        exact Nat.max_le.mpr ⟨ia (by omega),ib (by omega)⟩
    | succ j ih =>
      intro W hh
      obtain ⟨Y,y,ly,a⟩ := ih W (by omega)
      obtain ⟨Z,z,lz,b⟩ := Y.raise (by omega)
      refine ⟨Z,y.trans z,by omega,?_⟩
      intro r hr hv
      induction r with
      | zero => exact Nat.zero_le _
      | var x => exact Nat.le_trans (hv x) (y.trans z).le
      | more r _ =>
        simp only [depth] at hr
        exact Nat.le_trans (Nat.succ_le_succ (a r (by omega) hv)) (Nat.le_trans Nat.lt_two_pow_self b)
      | exp r _ =>
        simp only [depth] at hr
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (a r (by omega) hv)) b
      | join r r' ia ib =>
        simp only [depth] at hr
        exact Nat.max_le.mpr ⟨ia (by omega),ib (by omega)⟩
  obtain ⟨Y,y,l,a⟩ := go (depth r) W hh
  exact ⟨Y,y,l,a r (Nat.le_refl _) hv⟩
end BBZ.DOne.Sched
#print axioms BBZ.DOne.Sched.World.ind
