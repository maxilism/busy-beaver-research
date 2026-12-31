-- maxilism | CC BY 4.0 for original contributions
import Tape155
/- A tree is a leaf 0 or a node 1 followed by its two subtrees.
   The evaluator works on the preorder encoding. -/
set_option autoImplicit false
namespace FreeReturn

/-! ### Words over 1 (true) and 0 (false) -/
def lt : Bool → Let | true => .o | false => .z
def rb : List Bool → S → S
  | [], r => r
  | b::w, r => lt b ;; rb w r
/-- The word w, read from left to right, to the left of the boundary. -/
def lb : List Bool → S → S
  | [], l => l
  | b::w, l => lb w (lt b ;; l)
theorem rb_app (u v : List Bool) (r : S) : rb (u++v) r = rb u (rb v r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,rb,ih]
theorem lb_app (u v : List Bool) (l : S) : lb (u++v) l = lb v (lb u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,lb,ih]
def bl : S := fun _ => .d
theorem bl_eq : .d ;; bl = bl := by funext n; cases n <;> rfl

theorem passR (p : Port) (h : ∀ b l r, Later (at_ p l (lt b ;; r)) (at_ p (lt b ;; l) r))
    (w : List Bool) (l r : S) : Star (at_ p l (rb w r)) (at_ p (lb w l) r) := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih => exact (h b l _).s.t (ih _)
theorem passL (p : Port) (h : ∀ b l r, Later (at_ p (lt b ;; l) r) (at_ p l (lt b ;; r)))
    (w : List Bool) (l r : S) : Star (at_ p (lb w l) r) (at_ p l (rb w r)) := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih => exact (ih _).t (h b l _).s

theorem pB (w : List Bool) (l r : S) : Star (at_ .B l (rb w r)) (at_ .B (lb w l) r) :=
  passR .B (fun b l r => by cases b; exact wB_z l r; exact wB_o l r) w l r
theorem pKY (w : List Bool) (l r : S) : Star (at_ .KY l (rb w r)) (at_ .KY (lb w l) r) :=
  passR .KY (fun b l r => by cases b; exact wKY_z l r; exact wKY_o l r) w l r
theorem pCF (w : List Bool) (l r : S) : Star (at_ .CF l (rb w r)) (at_ .CF (lb w l) r) :=
  passR .CF (fun b l r => by cases b; exact wCF_z l r; exact wCF_o l r) w l r
theorem pES (w : List Bool) (l r : S) : Star (at_ .ES l (rb w r)) (at_ .ES (lb w l) r) :=
  passR .ES (fun b l r => by cases b; exact wES_z l r; exact wES_o l r) w l r
theorem pSR (w : List Bool) (l r : S) : Star (at_ .SR l (rb w r)) (at_ .SR (lb w l) r) :=
  passR .SR (fun b l r => by cases b; exact wSR_z l r; exact wSR_o l r) w l r
theorem pF (w : List Bool) (l r : S) : Star (at_ .F (lb w l) r) (at_ .F l (rb w r)) :=
  passL .F (fun b l r => by cases b; exact wF_z l r; exact wF_o l r) w l r
theorem pRW (w : List Bool) (l r : S) : Star (at_ .RW (lb w l) r) (at_ .RW l (rb w r)) :=
  passL .RW (fun b l r => by cases b; exact wRW_z l r; exact wRW_o l r) w l r
def cz : Bool → Port | true => .C1 | false => .C0
def sh : Bool → Port | true => .S1 | false => .S0
theorem pC (c : Bool) (w : List Bool) (l r : S) : Star (at_ (cz c) (lb w l) r) (at_ (cz c) l (rb w r)) := by
  refine passL (cz c) (fun b l r => ?_) w l r
  cases c <;> cases b
  · exact wC0_z l r
  · exact wC0_o l r
  · exact wC1_z l r
  · exact wC1_o l r

/-- Shifting a word left by one letter: the carry c enters at the right end. -/
theorem shift (w : List Bool) (c a : Bool) (u : List Bool) (l r : S) (h : w ++ [c] = a :: u) :
    Star (at_ (sh c) (lb w l) r) (at_ (sh a) l (rb u r)) := by
  induction w generalizing l a u with
  | nil => cases h; exact .refl _
  | cons b w ih =>
    have h : b :: (w ++ [c]) = a :: u := h
    obtain ⟨h1,h2⟩ := List.cons.inj h
    rw [← h1,← h2]
    obtain ⟨a',u',e⟩ : ∃ a' u', w ++ [c] = a' :: u' := by
      cases w with
      | nil => exact ⟨_,_,rfl⟩
      | cons x w => exact ⟨_,_,rfl⟩
    rw [e]
    refine (ih a' u' (lt b ;; l) e).t ?_
    exact (show Later (at_ (sh a') (lt b ;; l) (rb u' r)) (at_ (sh b) l (lt a' ;; rb u' r)) by
      cases a' <;> cases b
      · exact wS0_z _ _
      · exact wS0_o _ _
      · exact wS1_z _ _
      · exact wS1_o _ _).s

/-! ### Trees in preorder. The balance argument is the induction on the tree. -/
inductive Tr | z | n (a b : Tr)
/-- The code without its last letter 0: a balanced word. -/
def bd : Tr → List Bool
  | .z => []
  | .n a b => true :: (bd a ++ false :: bd b)
def code (t : Tr) : List Bool := bd t ++ [false]
theorem code_z : code .z = [false] := rfl
theorem code_n (a b : Tr) : code (.n a b) = true :: (code a ++ code b) := by simp [code,bd]
/-- Self-delimiting: a code is never a proper prefix situation, whatever follows. -/
theorem code_prefix (t : Tr) : ∀ (u : Tr) (r s : List Bool), code t ++ r = code u ++ s → t = u ∧ r = s := by
  induction t with
  | z => intro u r s h; cases u with
    | z => exact ⟨rfl, by simpa [code,bd] using h⟩
    | n a b => simp [code,bd] at h
  | n a b ih jh => intro u r s h; cases u with
    | z => simp [code,bd] at h
    | n c d =>
      rw [code_n,code_n] at h
      simp only [List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
      obtain ⟨h1,h2⟩ := ih _ _ _ h
      obtain ⟨h3,h4⟩ := jh _ _ _ h2
      exact ⟨by rw [h1,h3],h4⟩
theorem bd_shape (b : Tr) : ∀ a, ∃ w, bd (.n a b) = true :: (w ++ [false]) := by
  induction b with
  | z => intro a; exact ⟨bd a, rfl⟩
  | n c d _ ih =>
    intro a; obtain ⟨w,e⟩ := ih c
    exact ⟨bd a ++ false :: true :: w, by rw [bd,e]; simp⟩

theorem E_bd (t : Tr) (l r : S) : Star (at_ .E l (rb (bd t) r)) (at_ .E (lb (bd t) l) r) := by
  induction t generalizing l r with
  | z => exact .refl _
  | n a b ih jh =>
    simp only [bd,rb,rb_app,lb,lb_app]
    refine (wE_o l _).s.t ?_
    refine (ih _ _).t ?_
    refine (wE_z _ _).s.t ?_
    refine (pF _ _ _).t ?_
    refine (wF_h _ _).s.t ?_
    refine (pB _ _ _).t ?_
    refine (wB_h _ _).s.t ?_
    exact jh _ _
/-- The scanner. From the left end of one coded object the head finds its last letter, marks it
    with `#`, restores all other letters and returns to the left end. -/
theorem scan (t : Tr) (l r : S) : Later (at_ .E l (rb (code t) r)) (at_ .F l (rb (bd t) (.h ;; r))) := by
  rw [code,rb_app]
  exact Many.trans (E_bd t l _) (Later.t (wE_z _ _) (pF _ _ _))

/-! ### Shifts next to a separator -/
theorem ky (w : List Bool) (l r : S) :
    Star (at_ .KY (.o ;; l) (rb (w ++ [false]) (.h ;; r)))
      (at_ .S1 l (rb (w ++ [false]) (.h ;; .d ;; r))) := by
  refine (pKY _ _ _).t ?_
  rw [lb_app]
  refine (wKY_zh _ _).s.t ?_
  exact shift (true :: w) false true (w ++ [false]) l _ rfl
theorem ky' (w : List Bool) (l r : S) :
    Star (at_ .KY l (rb (true :: (w ++ [false])) (.h ;; r)))
      (at_ .S1 l (rb (w ++ [false]) (.h ;; .d ;; r))) :=
  (wKY_o l _).s.t (ky w l r)

/-- Deleting the separator nearest to the right end. A new letter 0 appears at the end:
    this is where the two modified B windows create a further marker. -/
def Z0 (s : List Bool) : Prop := s = [] ∨ ∃ w, s = w ++ [false]
theorem Z0.snoc (s : List Bool) : Z0 (s ++ [false]) := .inr ⟨s,rfl⟩
theorem Z0.app {s : List Bool} (u : List Bool) (h : Z0 s) (hu : Z0 u) : Z0 (u ++ s) := by
  rcases h with rfl | ⟨w,rfl⟩
  · simpa using hu
  · exact .inr ⟨u ++ w, by simp⟩
theorem Z0.cd (t : Tr) : Z0 (code t) := .inr ⟨_,rfl⟩
theorem del {s : List Bool} (h : Z0 s) (l : S) :
    Star (at_ .B (.h ;; l) (rb s bl)) (at_ .RW l (rb (s ++ [false]) bl)) := by
  rcases h with rfl | ⟨w,rfl⟩
  · have e := (wB_hd l bl).s
    rw [bl_eq] at e; exact e
  · refine (pB _ _ _).t ?_
    rw [lb_app]
    have e := (wB_zd (lb w (.h ;; l)) bl).s
    rw [bl_eq] at e
    refine e.t ?_
    obtain ⟨a,u,k⟩ : ∃ a u, w ++ [false] = a :: u := by
      cases w with
      | nil => exact ⟨_,_,rfl⟩
      | cons x w => exact ⟨_,_,rfl⟩
    refine (shift w false a u _ _ k).t ?_
    rw [k]
    simp only [List.cons_append,rb,rb_app]
    cases a
    · exact (wS0_h _ _).s
    · exact (wS1_h _ _).s

/-! ### Wiping one object: every letter becomes `#`, then all marks are deleted -/
def hs : Nat → S → S
  | 0, l => l
  | n+1, l => .h ;; hs n l
theorem hs_comm (n : Nat) (l : S) : hs n (.h ;; l) = .h ;; hs n l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hs,ih]
theorem pKZ (w : List Bool) (l r : S) : Star (at_ .KZ l (rb w r)) (at_ .KZ (hs w.length l) r) := by
  induction w generalizing l with
  | nil => exact .refl _
  | cons b w ih =>
    have e : Later (at_ .KZ l (lt b ;; rb w r)) (at_ .KZ (.h ;; l) (rb w r)) := by
      cases b
      · exact wKZ_z _ _
      · exact wKZ_o _ _
    have k := e.s.t (ih _)
    rw [hs_comm] at k; exact k
theorem wipe (n : Nat) (l : S) : ∀ {s : List Bool}, Z0 s →
    Star (at_ .B (hs (n+1) l) (rb s bl)) (at_ .RW l (rb (s ++ List.replicate (n+1) false) bl)) := by
  induction n with
  | zero => intro s h; exact del h l
  | succ n ih =>
    intro s h
    refine (del h _).t ?_
    refine (wRW_h _ _).s.t ?_
    have k := ih (Z0.snoc s)
    rw [List.append_assoc] at k
    exact k

/-- Return to the left end: the blank there leads to D0. -/
theorem home (w v : List Bool) : Star (at_ .RW (lb w bl) (rb v bl)) (at_ .D0 bl (rb (w ++ v) bl)) := by
  refine (pRW _ _ _).t ?_
  have e := (wRW_d bl (rb w (rb v bl))).s
  rw [bl_eq] at e; rw [rb_app]; exact e

/-- Object s, between K 0 and the rest, is wiped, at the price of |s|+1 new markers. -/
theorem kill (s : Tr) (K : List Bool) {v : List Bool} (hv : Z0 v) :
    Later (at_ .E (.d ;; .h ;; lb K bl) (rb (code s) (rb v bl)))
      (at_ .D0 bl (rb (K ++ false :: (v ++ List.replicate ((code s).length+1) false)) bl)) := by
  refine (scan s _ _).t ?_
  refine (wF_hd _ _).s.t ?_
  refine (pKZ _ _ _).t ?_
  refine (wKZ_h _ _).s.t ?_
  rw [hs_comm]
  refine (wipe ((bd s).length+1) _ hv).t ?_
  have k := home (K ++ [false]) (v ++ List.replicate ((code s).length+1) false)
  rw [lb_app,List.append_assoc] at k
  rw [show (bd s).length + 1 + 1 = (code s).length + 1 by simp [code]]
  exact k

/-! ### Copying -/
/-- The letter c is appended to the word left of `#`, which moves left by one. -/
theorem push (c : Bool) (w : List Bool) (r : S) :
    Star (at_ (cz c) (.h ;; lb (true :: w) bl) (.o ;; r))
      (at_ .CF (.o ;; .h ;; lb (true :: (w ++ [c])) bl) r) := by
  have e : Later (at_ (cz c) (.h ;; lb (true :: w) bl) (.o ;; r)) (at_ (sh c) (lb (true :: w) bl) (.h ;; .o ;; r)) := by
    cases c
    · exact wC0_h _ _
    · exact wC1_h _ _
  refine e.s.t ?_
  refine (shift (true :: w) c true (w ++ [c]) bl _ rfl).t ?_
  have k := wS1_dd bl (rb (w ++ [c]) (.h ;; .o ;; r))
  rw [bl_eq,bl_eq] at k
  refine k.s.t ?_
  refine (pSR _ _ _).t ?_
  exact (wSR_ho _ _).s

/-- `P u # 1 Q u . v #` becomes `P u v 0 # 1 Q u v 0 #`: a coded object is copied. -/
theorem copy (q : List Bool) (p : List Bool) (r : S) (v : List Bool) : ∀ u : List Bool,
    Star (at_ .CF (lb (true :: (q ++ u)) (.h ;; lb (true :: (p ++ u)) bl)) (.d ;; rb v (.h ;; r)))
      (at_ .B (.h ;; lb (true :: (q ++ u ++ v ++ [false])) (.h ;; lb (true :: (p ++ u ++ v ++ [false])) bl)) r) := by
  induction v with
  | nil =>
    intro u
    refine (wCF_dh _ _).s.t ?_
    refine (pC false _ _ _).t ?_
    refine (push false _ _).t ?_
    refine (pCF _ _ _).t ?_
    refine (wCF_z _ _).s.t ?_
    refine (wCF_h _ _).s.t ?_
    simp only [lb,lb_app,List.append_nil]
    exact .refl _
  | cons b v ih =>
    intro u
    have e : Later (at_ .CF (lb (true :: (q ++ u)) (.h ;; lb (true :: (p ++ u)) bl)) (.d ;; lt b ;; rb v (.h ;; r)))
        (at_ (cz b) (lb (true :: (q ++ u)) (.h ;; lb (true :: (p ++ u)) bl)) (lt b ;; .d ;; rb v (.h ;; r))) := by
      cases b
      · exact wCF_dz _ _
      · exact wCF_do _ _
    refine e.s.t ?_
    refine (pC b _ _ _).t ?_
    refine (push b _ _).t ?_
    refine (pCF _ _ _).t ?_
    have e : Later (at_ .CF (lb (q ++ u) (.o ;; .h ;; lb (true :: (p ++ u ++ [b])) bl)) (lt b ;; .d ;; rb v (.h ;; r)))
        (at_ .CF (lt b ;; lb (q ++ u) (.o ;; .h ;; lb (true :: (p ++ u ++ [b])) bl)) (.d ;; rb v (.h ;; r))) := by
      cases b
      · exact wCF_z _ _
      · exact wCF_o _ _
    refine e.s.t ?_
    have k := ih (u ++ [b])
    simp only [lb,lb_app,List.append_assoc,List.cons_append,List.nil_append] at k ⊢
    exact k

/-! ### The transitions. Blanks surround every configuration. -/
abbrev D (w : List Bool) : Cfg := at_ .D0 bl (rb w bl)

/-- Application: `11100 P Q e S` becomes `P e 1 Q e S 00`. -/
theorem app_step (p₁ p₂ q₁ q₂ e : Tr) {s : List Bool} (hs : Z0 s) :
    Later (D (true :: true :: true :: false :: false ::
        (code (.n p₁ p₂) ++ (code (.n q₁ q₂) ++ (code e ++ s)))))
      (D (code (.n p₁ p₂) ++ (code e ++ true :: (code (.n q₁ q₂) ++ (code e ++ (s ++ [false,false])))))) := by
  obtain ⟨p,hp⟩ := bd_shape p₂ p₁
  obtain ⟨q,hq⟩ := bd_shape q₂ q₁
  simp only [D,rb,rb_app]
  -- the function part
  refine (wD0_ooozz _ _).t ?_
  refine (scan _ _ _).s.t ?_
  rw [hp]
  refine (wF_hzd _ _).s.t ?_
  refine (ky' p _ _).t ?_
  refine (wS1_zd _ _).s.t ?_
  refine (ky p _ _).t ?_
  refine (wS1_dd _ _).s.t ?_
  refine (pSR _ _ _).t ?_
  refine (wSR_hd _ _).s.t ?_
  refine (wE_dd _ _).s.t ?_
  -- the argument
  refine (scan _ _ _).s.t ?_
  rw [hq]
  refine (wF_od _ _).s.t ?_
  refine (ky' q _ _).t ?_
  refine (wS1_od _ _).s.t ?_
  refine (pB _ _ _).t ?_
  refine (wB_h _ _).s.t ?_
  refine (wE_zd _ _).s.t ?_
  -- the environment, copied letter by letter
  refine (scan _ _ _).s.t ?_
  rw [lb_app]
  refine (wF_zzd _ _).s.t ?_
  refine (pC false (true :: true :: q) _ _).t ?_
  simp only [bl_eq]
  refine (push false (p ++ [false]) _).t ?_
  have k := passR .CF (fun b l r => by cases b; exact wCF_z l r; exact wCF_o l r)
    (true :: (q ++ [false,false])) (.o ;; .h ;; lb (true :: (p ++ [false] ++ [false])) bl)
    (.d ;; rb (bd e) (.h ;; rb s bl))
  simp only [rb,rb_app] at k
  refine k.t ?_
  have k := copy (true :: (q ++ [false,false])) (p ++ [false] ++ [false]) (rb s bl) (bd e) []
  simp only [List.append_nil] at k
  refine Star.t (b := _) k ?_
  -- both separators go, two markers come
  refine (del hs _).t ?_
  refine (pRW _ _ _).t ?_
  refine (wRW_h _ _).s.t ?_
  have k := del (s := true :: (true :: (q ++ [false,false]) ++ bd e ++ [false]) ++ (s ++ [false]))
    ((Z0.snoc s).app _ (.inr ⟨true :: (true :: (q ++ [false,false]) ++ bd e),by simp⟩))
    (lb (true :: (p ++ [false] ++ [false] ++ bd e ++ [false])) bl)
  rw [rb_app] at k
  refine Star.t (b := _) k ?_
  have k := home (true :: (p ++ [false] ++ [false] ++ bd e ++ [false]))
    (true :: (true :: (q ++ [false,false]) ++ bd e ++ [false]) ++ (s ++ [false]) ++ [false])
  have h1 : code (.n p₁ p₂) = true :: (p ++ [false] ++ [false]) := by rw [code,hp]; simp
  have h2 : code (.n q₁ q₂) = true :: (q ++ [false,false]) := by rw [code,hq]; simp
  rw [h1,h2,code]
  refine Star.t (b := _) k ?_
  simp only [List.append_assoc,List.cons_append,List.nil_append,rb,rb_app]
  exact .refl _

/-- Abstraction: `1100 P Y` becomes `P 1 Y`. With Y = e c S this puts the entry c into the environment. -/
theorem lam_step (p₁ p₂ : Tr) (y : List Bool) :
    Later (D (true :: true :: false :: false :: (code (.n p₁ p₂) ++ y)))
      (D (code (.n p₁ p₂) ++ true :: y)) := by
  obtain ⟨p,hp⟩ := bd_shape p₂ p₁
  simp only [D,rb,rb_app]
  refine (wD0_oozz _ _).t ?_
  refine (scan _ _ _).s.t ?_
  refine (wF_dzd _ _).s.t ?_
  refine (pES _ _ _).t ?_
  refine (wES_h _ _).s.t ?_
  refine (shift (bd (.n p₁ p₂)) false true (p ++ [false,false]) _ _ (by rw [hp]; simp)).t ?_
  refine (wS1_h _ _).s.t ?_
  have k := (wRW_d (.d ;; bl) (.o ;; rb (p ++ [false,false]) (.o ;; rb y bl))).s
  rw [bl_eq,bl_eq] at k
  have h1 : code (.n p₁ p₂) = true :: (p ++ [false,false]) := by rw [code,hp]; simp
  simp only [bl_eq,h1]; exact k

/-- The tree of the de Bruijn index j. Its code is `(10)^j 100`. -/
def vt : Nat → Tr
  | 0 => .n .z .z
  | j+1 => .n .z (vt j)
def vrest : Nat → List Bool
  | 0 => [false]
  | j+1 => code (vt j)
theorem vt_code (j : Nat) : code (vt j) = true :: false :: vrest j := by
  cases j <;> simp [vt,code_n,code_z,vrest]
theorem var_pass (j : Nat) : ∀ l r : S,
    Star (at_ .VR (.z ;; .o ;; l) (rb (vrest j) (.o ;; r))) (at_ .E (.d ;; .d ;; lb (bd (vt j)) l) r) := by
  induction j with
  | zero => intro l r; exact (wVR_zo _ _).s
  | succ j ih =>
    intro l r
    rw [vrest,vt_code]
    exact (wVR_oz _ _).s.t (ih _ _)

/-- Index j+1: `(10)^(j+1) 100 1 e c S` becomes `(10)^j 100 e S 0^(|c|+1)`. -/
theorem next_step (j : Nat) (e c : Tr) {s : List Bool} (hs : Z0 s) :
    Later (D (code (vt (j+1)) ++ true :: (code e ++ (code c ++ s))))
      (D (code (vt j) ++ (code e ++ (s ++ List.replicate ((code c).length+1) false)))) := by
  have h1 : code (vt (j+1)) = true :: false :: true :: false :: vrest j := by
    rw [vt_code (j+1),vrest,vt_code]
  rw [h1]
  simp only [D,List.cons_append,rb,rb_app]
  refine (wD0_ozoz _ _).t ?_
  refine (var_pass j _ _).t ?_
  rw [bl_eq,bl_eq]
  refine (scan _ _ _).s.t ?_
  refine (wF_dd _ _).s.t ?_
  have mid : Star (at_ .KY (.d ;; .h ;; lb (bd (vt j)) bl) (rb (bd e) (.h ;; rb (code c) (rb s bl))))
      (at_ .E (.d ;; .h ;; lb (bd e) (.z ;; lb (bd (vt j)) bl)) (rb (code c) (rb s bl))) := by
    cases e with
    | z => exact (wKY_hdh _ _).s
    | n e₁ e₂ =>
      obtain ⟨w,hw⟩ := bd_shape e₂ e₁
      rw [hw]
      refine (ky' w _ _).t ?_
      refine (wS1_hd _ _).s.t ?_
      refine (pSR _ _ _).t ?_
      exact (wSR_hd _ _).s
  refine mid.t ?_
  have k := (kill c (bd (vt j) ++ false :: bd e) hs).s
  simp only [lb_app,lb] at k
  refine Star.t (b := _) k ?_
  simp only [code,List.append_assoc,List.cons_append,rb_app,rb]
  exact .refl _

/-- Index 0: `100 1 e c S` becomes `0 c S 0^(|e|+1)`. -/
theorem hit_step (e c : Tr) {s : List Bool} (hs : Z0 s) :
    Later (D (code (vt 0) ++ true :: (code e ++ (code c ++ s))))
      (D (false :: (code c ++ (s ++ List.replicate ((code e).length+1) false)))) := by
  simp only [D,vt_code,vrest,List.cons_append,List.nil_append,rb,rb_app]
  refine (wD0_ozzo _ _).t ?_
  have k := (kill e [] (hs.app (code c) (Z0.cd c))).s
  simp only [lb,rb_app,List.nil_append,List.append_assoc,rb] at k
  rw [bl_eq,bl_eq]
  exact k

/-- Leading zeros at D0 lead to the skipping loop D1 (state 115). -/
abbrev K (w : List Bool) : Cfg := at_ .D1 bl (rb w bl)
theorem skip_step (w : List Bool) : Later (D (false :: w)) (K w) := by
  have k := wD0_z bl (rb w bl); rw [bl_eq] at k; exact k
theorem more_step (w : List Bool) : Later (K (false :: w)) (K w) := by
  have k := wD1_z bl (rb w bl); rw [bl_eq] at k; exact k
/-- The leading 1 of an entry is erased and its closure becomes the configuration. -/
theorem enter_step (w : List Bool) : Later (K (true :: w)) (D w) := by
  have k := wD1_o bl (rb w bl); rw [bl_eq] at k; exact k
theorem halt_step (n : Nat) : ∃ c, Later (K (List.replicate n false)) c ∧ c.q = 155 := by
  induction n with
  | zero =>
    obtain ⟨c,h,e⟩ := wD1_halt bl bl
    rw [bl_eq] at h
    exact ⟨c,⟨2,by decide,h⟩,e⟩
  | succ n ih =>
    obtain ⟨c,h,e⟩ := ih
    exact ⟨c,(more_step _).t h.s,e⟩

end FreeReturn
#print axioms FreeReturn.scan
#print axioms FreeReturn.app_step
#print axioms FreeReturn.lam_step
#print axioms FreeReturn.next_step
#print axioms FreeReturn.hit_step
#print axioms FreeReturn.halt_step
