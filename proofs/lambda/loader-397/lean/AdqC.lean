-- maxilism | CC BY 4.0
import AdqB

/-! Adequacy: the rules for λ, Π and codomains. Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
open Lev BBZ.Free
variable {g h l : Ctx} {i j k : Lev} {M P m D : Nat} {Γ Δ : Hyps g} {κ κ' a b : Kind} {G G' : List Kind}
variable {E : List (Con G .st)} {A B C : Con G .st} {r u t : Tm}

theorem up2_l (m m' : Nat) : m ≤ up2 m m' := by have := up2_ge m m'; omega
theorem up2_r (m m' : Nat) : m' ≤ up2 m m' := by have := up2_ge m m'; omega
theorem up2_add (m m' : Nat) : m+m' ≤ up2 m m' := by have := up2_ge m m'; omega

theorem adq_lam (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 2*(Tm.lam r t).size+10 ≤ P) (hm : (Con.fn false A B).m ≤ m) (hA : A.el.m ≤ m)
    (p : Adq M P D G E r A.el) (q : Adq M P D G (A::E) t B) : Adq M P (D+kk m) G E (.lam r t) (.fn false A B) := by
  intro g Γ ρ vs z hv hc hz
  have := kk_ge l
  simp only [Con.m] at hm hA; simp only [Tm.size] at hP
  have sA := Nat.mul_le_mul (show A.m ≤ m by omega) (show A.m ≤ m by omega)
  have sB := Nat.mul_le_mul (show B.m ≤ m by omega) (show B.m ≤ m by omega)
  refine .mono (.haveCC (d:=D+m*m+1000) A ρ hc (by omega) (by omega) ?_) (by omega)
  refine .mono (.haveCC (d:=D+900) B ρ (hc.sub fun _ h => .tail _ h) (by omega) (by omega) ?_) (by omega)
  have e0 : Ext Γ (fun v => v) (CC (cls sys B ρ)::CC (cls sys A ρ)::Γ) := Ext.id.tail.tail
  refine .mono (.openK (d:=800) p q (hv.sub fun _ h => .tail _ (.tail _ h)) (hc.sub fun _ h => .tail _ (.tail _ h)) (by omega) (by simp only [Con.m]; omega) (by omega)
    (.tail _ (.head _)) (.head _) fun σ Θ m1 m2 e h1 h2 => ?_) (by omega)
  rw [In_ren]
  have cA := Prv.clsAt (.tail _ (.head _)) e; have cB := Prv.clsAt (.head _) e
  have hz1 := Is_mem e (.tail _ (.tail _ hz))
  refine .mono (.fnI (d:=D+700) (.mono (.upK (d:=1) m1 m2 (by omega) fun τ Ξ k f hk => ?_) (by omega)) ?_) (by omega)
  · refine .snI (m:=k) fun v h => ?_
    have a1 := h _ (f _ h1); have a2 := h _ (f _ h2); have a3 := h _ (Is_mem f hz1); have a4 := h _ hk
    refine ⟨false,_,a3,(Len.lam (A:=r.sub _) (t:=t.sub _) ?_ ?_).mono (by rw [show v k = _ from a4]; exact up2_add _ _)⟩
    · simp only [List.map_map] at a1 ⊢; exact a1
    · simp only [List.map_map] at a2 ⊢; exact a2
  · intro h' τ Ξ a w f ha hw
    have cA' := Prv.clsAt cA f; have cB' := Prv.clsAt cB f
    refine .mono (.snK (d:=D+600) (by omega) (.mono (.i1 (d:=0) cA' (.hyp ha)) (by omega)) fun τ1 Ξ1 m3 f1 h3 => ?_) (by omega)
    refine .mono (.upK (d:=D+500) (τ1 (τ m1)) m3 (by omega) fun τ2 Ξ2 k f2 hk => ?_) (by omega)
    rw [ren_ren]
    have f3 : Ext Ξ (fun v => τ2 (τ1 v)) Ξ2 := Ext.comp f1 f2
    refine .mono (.have' (d:=D+400) (.ar fun v => ∃ t, v (τ2 (τ1 a)) = code false t) (Nat.zero_le _) (.arith fun v h => ?_) ?_) (by omega)
    · obtain ⟨_,_,u,_,e2,_⟩ := h _ (f3 _ hw); exact ⟨u,e2⟩
    have f4 : Ext Ξ (fun v => τ2 (τ1 v)) (.ar (fun v => ∃ t, v (τ2 (τ1 a)) = code false t)::Ξ2) := f3.tail
    have f5 := Ext.comp f f4
    have f6 := Ext.comp e f5
    refine .mono (.bodyK (d:=100) q ((hv.sub fun _ h => .tail _ (.tail _ h)).ext f6) ((hc.sub fun _ h => .tail _ (.tail _ h)).ext f6) (by omega) (by omega)
      (x:=τ2 (τ1 a)) (by have t := f4.in ha; simp only [Env.ren_ren] at t; exact t) (.head _) fun τ3 Ξ3 zt f7 h7 h8 => ?_) (by omega)
    rw [ren_ren,In_ren]
    have f8 := Ext.comp f4 f7
    refine .mono (.i3 (d:=0) (z':=zt) (k:=τ3 k) (Prv.clsAt cB' f8) (.arith fun v h => ?_) (.hyp ?_)) (by omega)
    · have a1 := h _ (Ext.comp f f8 _ h1); have a3 := h _ (Is_mem (Ext.comp f f8) hz1)
      have a4 := h _ (f8 _ hw); have a5 := h _ h7; have a6 := h _ (f7 _ (.tail _ hk)); have a7 := h _ (Ext.comp f2.tail f7 _ h3)
      obtain ⟨b,s,u,e1,e2,e3⟩ := a4
      obtain ⟨c,u',e4,l4⟩ := a7
      obtain ⟨rfl,rfl⟩ := code_inj ((show _ = code b s from e1).symm.trans a3)
      obtain ⟨rfl,rfl⟩ := code_inj ((show _ = code c u' from e4).symm.trans e2)
      refine ⟨false,_,_,e3,(show v zt = _ from a5).trans ?_,.beta _ ?_ ?_⟩
      · congr 1
        simp only [List.map_cons,asg_cons,List.map_map]
        rw [show tm (v (τ3 (τ2 (τ1 a)))) = u' from by rw [show v (τ3 (τ2 (τ1 a))) = code false u' from e2,tm_code]]
        rw [← Tm.sub_push]; rfl
      · have : v (τ3 k) = up2 _ _ := a6
        rw [this]; simp only [List.map_map] at a1 ⊢; exact a1.mono (up2_l _ _)
      · have : v (τ3 k) = up2 _ _ := a6
        rw [this]; exact l4.mono (up2_r _ _)
    · simp only [Env.ren_ren] at h8 ⊢; exact h8

theorem adq_pi (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 2*(Tm.pi r t).size+10 ≤ P) (hm : (Con.fn false A B).el.m ≤ m)
    (p : Adq M P D G E r A.el) (q : Adq M P D G (A::E) t B.el) : Adq M P (D+kk m) G E (.pi r t) (Con.fn false A B).el := by
  intro g Γ ρ vs z hv hc hz
  have := kk_ge l
  simp only [Con.m] at hm; simp only [Tm.size] at hP
  have sA := Nat.mul_le_mul (show A.m ≤ m by omega) (show A.m ≤ m by omega)
  have sB := Nat.mul_le_mul (show B.m ≤ m by omega) (show B.m ≤ m by omega)
  have sB' := Nat.mul_le_mul (show B.el.m ≤ m by simp only [Con.m]; omega) (show B.el.m ≤ m by simp only [Con.m]; omega)
  refine .mono (.haveCC (d:=D+2*(m*m)+1010) A ρ hc (by omega) (by omega) ?_) (by omega)
  refine .mono (.haveCC (d:=D+m*m+1000) B ρ (hc.sub fun _ h => .tail _ h) (by omega) (by omega) ?_) (by omega)
  refine .mono (.haveCC (d:=D+980) B.el ρ (hc.sub fun _ h => .tail _ (.tail _ h)) (by simp only [Con.m]; omega) (by omega) ?_) (by omega)
  refine .mono (.openK (d:=900) p q (hv.sub fun _ h => .tail _ (.tail _ (.tail _ h))) (hc.sub fun _ h => .tail _ (.tail _ (.tail _ h))) (by omega) (by simp only [Con.m]; omega) (by simp only [Con.m]; omega)
    (.tail _ (.tail _ (.head _))) (.head _) fun σ Θ m1 m2 e h1 h2 => ?_) (by omega)
  rw [In_ren]
  have cA := Prv.clsAt (.tail _ (.tail _ (.head _))) e; have cB := Prv.clsAt (.tail _ (.head _)) e
  have hz1 := Is_mem e (.tail _ (.tail _ (.tail _ hz)))
  refine .mono (.fnI (q:=true) (d:=D+800) (.mono (.upK (d:=1) m1 m2 (by omega) fun τ Ξ k f hk => ?_) (by omega)) ?_) (by omega)
  · refine .snI (m:=k) fun v h => ?_
    have a1 := h _ (f _ h1); have a2 := h _ (f _ h2); have a3 := h _ (Is_mem f hz1); have a4 := h _ hk
    refine ⟨false,_,a3,(Len.pi (A:=r.sub _) (t:=t.sub _) ?_ ?_).mono (by rw [show v k = _ from a4]; exact up2_add _ _)⟩
    · simp only [List.map_map] at a1 ⊢; exact a1
    · simp only [List.map_map] at a2 ⊢; exact a2
  intro h0 τ0 Ξ0 a0 w0 f0 _ hw0
  -- w0 is the type code of the product
  have hw1 : ∀ {h : Ctx} {η : Ren h0 h} {Ξ : Hyps h}, Ext Ξ0 η Ξ → ∀ v : VN h → Nat, (∀ a, Form.ar a ∈ Ξ → a v) →
      v (η w0) = code true ((Tm.pi r t).sub (asg ((vs.map fun x => η (τ0 (σ x))).map v))) := by
    intro h η Ξ f v hv
    have a3 := hv _ (Ext.comp f0 f |> fun f => Is_mem f hz1); obtain ⟨s,b1,b2⟩ := hv _ (f _ hw0)
    obtain ⟨_,rfl⟩ := code_inj ((show _ = code false s from b1).symm.trans a3)
    simp only [List.map_map] at b2 ⊢; exact b2
  refine .mono (.fnI (d:=D+700) (.mono (.upK (d:=1) (τ0 m1) (τ0 m2) (by omega) fun τ Ξ k f hk => ?_) (by omega)) ?_) (by omega)
  · refine .snI (m:=k) fun v h => ?_
    have a1 := h _ (Ext.comp f0 f _ h1); have a2 := h _ (Ext.comp f0 f _ h2); have a4 := h _ hk
    refine ⟨true,_,hw1 f v h,(Len.pi (A:=r.sub _) (t:=t.sub _) ?_ ?_).mono (by rw [show v k = _ from a4]; exact up2_add _ _)⟩
    · simp only [List.map_map] at a1 ⊢; exact a1
    · simp only [List.map_map] at a2 ⊢; exact a2
  · intro h' τ Ξ a w f' ha hw
    have f := Ext.comp f0 f'
    have cA' := Prv.clsAt cA f; have cB' := Prv.clsAt cB f
    rw [Env.ren_ren] at ha ⊢
    refine .mono (.snK (d:=D+600) (by omega) (.mono (.i1 (d:=0) cA' (.hyp ha)) (by omega)) fun τ1 Ξ1 m3 f1 h3 => ?_) (by omega)
    refine .mono (.upK (d:=D+500) (τ1 (τ (τ0 m1))) m3 (by omega) fun τ2 Ξ2 k f2 hk => ?_) (by omega)
    rw [ren_ren]
    have f3 : Ext Ξ (fun v => τ2 (τ1 v)) Ξ2 := Ext.comp f1 f2
    refine .mono (.have' (d:=D+400) (.ar fun v => ∃ t, v (τ2 (τ1 a)) = code false t) (Nat.zero_le _) (.arith fun v h => ?_) ?_) (by omega)
    · obtain ⟨_,_,u,_,e2,_⟩ := h _ (f3 _ hw); exact ⟨u,e2⟩
    have f4 : Ext Ξ (fun v => τ2 (τ1 v)) (.ar (fun v => ∃ t, v (τ2 (τ1 a)) = code false t)::Ξ2) := f3.tail
    have f5 := Ext.comp f f4
    have f6 := Ext.comp e f5
    refine .mono (.bodyK (d:=100) q ((hv.sub fun _ h => .tail _ (.tail _ (.tail _ h))).ext f6) ((hc.sub fun _ h => .tail _ (.tail _ (.tail _ h))).ext f6) (by omega) (by simp only [Con.m]; omega)
      (x:=τ2 (τ1 a)) (by have t := f4.in ha; simp only [Env.ren_ren] at t; exact t) (.head _) fun τ3 Ξ3 zt f7 h7 h8 => ?_) (by omega)
    rw [ren_ren,In_ren]
    -- the instance as a type code, and an inhabitant of B
    refine .mono (.numIb (d:=D+90) true t (τ3 (τ2 (τ1 a))::(vs.map fun x => τ3 (τ2 (τ1 (τ (τ0 (σ x))))))) (by omega) fun τ4 Ξ4 w2 f8 h9 => ?_) (by omega)
    refine .mono (.xK (d:=D+80) (by omega) fun τ5 Ξ5 x f9 h10 => ?_) (by omega)
    rw [In_ren,In_ren]
    have f10 := Ext.comp f8 f9
    have f11 := Ext.comp f7 f10
    have f12 := Ext.comp f4 f11
    have cB2 := Prv.clsAt cB' f12
    simp only [Env.ren_ren] at cB2 h8 ⊢
    have h8' := f10.in h8
    simp only [Env.ren_ren] at h8'
    refine .mono (.i3 (d:=18) (z':=τ5 w2) (k:=τ5 (τ4 (τ3 k))) cB2 (.arith fun v h => ?_) (.fnE (d:=10) (q:=true) (z:=τ5 (τ4 zt)) h8' (.inX (d:=0) cB2 h10) (.arith fun v h => ?_))) (by omega)
    · have a1 := h _ (Ext.comp f f12 _ h1)
      have a3 := hw1 (Ext.comp f' f12) v h
      have a4 := h _ (f12 _ hw); have a5 := h _ (Ib_mem f9 h9); have a6 := h _ (f11 _ (.tail _ hk)); have a7 := h _ (Ext.comp f2.tail f11 _ h3)
      obtain ⟨b,s,u,e1,e2,e3⟩ := a4
      obtain ⟨c,u',e4,l4⟩ := a7
      obtain ⟨rfl,rfl⟩ := code_inj ((show _ = code b s from e1).symm.trans a3)
      obtain ⟨rfl,rfl⟩ := code_inj ((show _ = code c u' from e4).symm.trans e2)
      refine ⟨true,_,_,e3,(show v (τ5 w2) = _ from a5).trans ?_,.cod _ ?_ ?_⟩
      · congr 1
        simp only [List.map_cons,asg_cons,List.map_map]
        rw [show tm (v (τ5 (τ4 (τ3 (τ2 (τ1 a)))))) = u' from by rw [show v (τ5 (τ4 (τ3 (τ2 (τ1 a))))) = code false u' from e2,tm_code]]
        rw [← Tm.sub_push]; rfl
      · have : v (τ5 (τ4 (τ3 k))) = up2 _ _ := a6
        rw [this]; simp only [List.map_map] at a1 ⊢; exact a1.mono (up2_l _ _)
      · have : v (τ5 (τ4 (τ3 k))) = up2 _ _ := a6
        rw [this]; exact l4.mono (up2_r _ _)
    · have a5 := h _ (Ib_mem f9 h9); have a6 := h _ (Ib_mem f10 h7)
      simp only [List.map_cons,List.map_map] at a5 a6
      exact ⟨_,a6,a5⟩

theorem adq_cod (l : 100 ≤ m) (hM : 6*m+1000 ≤ M) (hP : 2*(Tm.cod r u).size+10 ≤ P) (hm : (Con.fn false A B).el.m ≤ m)
    (p : Adq M P D G E r (Con.fn false A B).el) (q : Adq M P D G E u A) : Adq M P (D+kk m) G E (.cod r u) B.el := by
  intro g Γ ρ vs z hv hc hz
  have := kk_ge l
  have hm' := hm
  simp only [Con.m] at hm; simp only [Tm.size] at hP
  have sB := Nat.mul_le_mul (show B.m ≤ m by omega) (show B.m ≤ m by omega)
  have sX := Nat.mul_le_mul (show (Con.fn false A B).m ≤ m by simp only [Con.m]; omega) (show (Con.fn false A B).m ≤ m by simp only [Con.m]; omega)
  refine .mono (.haveCC (d:=D+m*m+1000) B ρ hc (by omega) (by omega) ?_) (by omega)
  refine .mono (.haveCC (d:=D+980) (.fn false A B) ρ (hc.sub fun _ h => .tail _ h) (by simp only [Con.m]; omega) (by omega) ?_) (by omega)
  have e0 : Ext Γ (fun v => v) (CC (cls sys (.fn false A B) ρ)::CC (cls sys B ρ)::Γ) := Ext.id.tail.tail
  refine .mono (.numIb (d:=D+900) false r vs (by omega) fun σ1 Θ1 zq e1 h1 => ?_) (by omega)
  refine .mono (.numIb (d:=D+890) false u (vs.map fun x => σ1 x) (by omega) fun σ2 Θ2 zu e2 h2 => ?_) (by omega)
  refine .mono (.numIb (d:=D+880) true r (vs.map fun x => σ2 (σ1 x)) (by omega) fun σ3 Θ3 wq e3 h3 => ?_) (by omega)
  refine .mono (.numIb (d:=D+870) true (.cod r u) (vs.map fun x => σ3 (σ2 (σ1 x))) (by simp only [Tm.size]; omega) fun σ4 Θ4 w1 e4 h4 => ?_) (by omega)
  refine .mono (.xK (d:=D+860) (by omega) fun σ5 Θ5 x e5 h5 => ?_) (by omega)
  simp only [ren_ren]
  have g4 := Ext.comp e4 e5; have g3 := Ext.comp e3 g4; have g2 := Ext.comp e2 g3; have g1 := Ext.comp e1 g2
  have g0 := Ext.comp e0 g1
  have k1 := Ib_mem g2 h1; have k2 := Ib_mem g3 h2; have k3 := Ib_mem g4 h3; have k4 := Ib_mem e5 h4
  have kz := Is_mem g0 hz
  simp only [List.map_map] at k1 k2 k3 k4
  have cB := Prv.clsAt (.tail _ (.head _)) g1; have cX := Prv.clsAt (.head _) g1
  rw [In_ren]
  let ρ' := ρ.ren fun v => σ5 (σ4 (σ3 (σ2 (σ1 v))))
  have sz1 := sz_In (Con.fn false A B).el ρ' (σ5 (σ4 (σ3 (σ2 zq)))); have sz2 := sz_In A ρ' (σ5 (σ4 (σ3 zu)))
  have sz3 := sz_In (Con.fn false A B) ρ' (σ5 (σ4 wq)); have sz4 := sz_In B ρ' (σ5 w1)
  simp only [Con.m] at sz1 sz3
  refine .mono (.have' (d:=D+850) (In (Con.fn false A B).el ρ' (σ5 (σ4 (σ3 (σ2 zq))))) (by omega) (.mono (p ρ' (vs.map fun x => σ5 (σ4 (σ3 (σ2 (σ1 x))))) _ (hv.ext g0) (hc.ext g0) ?_) (by omega)) ?_) (by omega)
  · exact k1
  refine .mono (.have' (d:=D+840) (In A ρ' (σ5 (σ4 (σ3 zu)))) (by omega) (.mono (.thin (q ρ' (vs.map fun x => σ5 (σ4 (σ3 (σ2 (σ1 x))))) _ (hv.ext g0) (hc.ext g0) ?_) fun _ h => .tail _ h) (by omega)) ?_) (by omega)
  · exact k2
  refine .mono (.have' (d:=D+830) (In (.fn false A B) ρ' (σ5 (σ4 wq))) (by omega) (.mono (.fnE (d:=10) (q:=true) (a:=x) (.tail _ (.head _)) (.inX (d:=0) (.tail _ (.tail _ cX)) (.tail _ (.tail _ h5))) (.arith fun v h => ?_)) (by omega)) ?_) (by omega)
  · exact ⟨_,h _ (.tail _ (.tail _ k1)),h _ (.tail _ (.tail _ k3))⟩
  refine .mono (.have' (d:=D+820) (In B ρ' (σ5 w1)) (by omega) (.mono (.fnE (d:=0) (a:=σ5 (σ4 (σ3 zu))) (.head _) (.hyp (.tail _ (.head _))) (.arith fun v h => ?_)) (by omega)) ?_) (by omega)
  · exact ⟨true,_,_,h _ (.tail _ (.tail _ (.tail _ k3))),h _ (.tail _ (.tail _ (.tail _ k2))),h _ (.tail _ (.tail _ (.tail _ k4)))⟩
  let Θ := In B ρ' (σ5 w1)::In (.fn false A B) ρ' (σ5 (σ4 wq))::In A ρ' (σ5 (σ4 (σ3 zu)))::In (Con.fn false A B).el ρ' (σ5 (σ4 (σ3 (σ2 zq))))::Θ5
  have tl : ∀ b, b ∈ Θ5 → b ∈ Θ := fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  refine .mono (.fnI (q:=true) (d:=D+800) ?_ ?_) (by omega)
  · refine .mono (.snK (d:=5) (by omega) (.mono (.i1 (d:=0) (tl _ cB) (.hyp (.head _))) (by omega)) fun τ Ξ k f hk => ?_) (by omega)
    refine .mono (.snI (d:=0) (m:=k) fun v h => ?_) (by omega)
    have a1 := h _ (Ib_mem f (tl _ k4)); have a2 := h _ (Is_mem f (tl _ kz)); obtain ⟨b,s,b1,b2⟩ := h _ hk
    obtain ⟨_,rfl⟩ := code_inj ((show _ = code b s from b1).symm.trans a1)
    refine ⟨false,_,a2,?_⟩
    simp only [List.map_map] at b2 ⊢; exact b2
  · intro h' τ Ξ a w f _ hw
    refine .mono (.inEq (d:=0) (x:=τ (σ5 w1)) (fun v h => ?_) (by omega) (.hyp (f.in (.head _)))) (by omega)
    have a1 := h _ (Ib_mem f (tl _ k4)); have a2 := h _ (Is_mem f (tl _ kz))
    obtain ⟨s,b1,b2⟩ := h _ hw
    obtain ⟨_,rfl⟩ := code_inj ((show _ = code false s from b1).symm.trans a2)
    refine (show v (τ (σ5 w1)) = _ from a1).trans (Eq.trans ?_ (show v w = _ from b2).symm)
    simp only [List.map_map]; rfl
end FiniteTypes
