-- maxilism | CC BY 4.0
import Typ
import Bound

/-! Derived rules of the system J, one for each way in which a rule of Loader's calculus is used.
    Calculus and proof method: hzyhhzy (Free Return). -/
set_option autoImplicit false
namespace FiniteTypes
variable {G G' G'' : List Kind} {κ a b : Kind} {m d : Nat} {E : List (Con G .st)} {r u q : Tm}

theorem J.up {m m' d d' : Nat} {C : Con G .st} (p : J m d G E r C) (l : m ≤ m') (l' : d ≤ d') : J m' d' G E r C := by
  refine .deep ?_ l'
  clear l'
  induction p with
  | star C h => exact .star C (by omega)
  | box C h => exact .box C (by omega)
  | var h h' => exact .var h (by omega)
  | app _ _ p q => exact .app p q
  | lam _ _ h p q => exact .lam p q (by omega)
  | pi _ _ h p q => exact .pi p q (by omega)
  | cod _ _ p q => exact .cod p q
  | inst D _ h h' ih => exact .inst D ih (by omega) (by omega)
  | gen _ h ih => exact .gen ih (by omega)
  | elall _ h ih => exact .elall ih (by omega)
  | allel _ h ih => exact .allel ih (by omega)
  | conv _ c ih => exact .conv ih (c.mono l)
  | weak A _ ih => exact .weak A ih
  | ren θ _ ih => exact .ren θ ih
  | deep _ h ih => exact .deep ih h

/-- The bound variable of an intersection becomes free. -/
theorem J.open {X : Con (κ::G) .st} (p : J m d G E r (.all κ X)) : J m (d+2) (κ::G) (E.map (Con.wk κ)) r X := by
  have h := p.le; simp only [Con.m] at h
  have t := J.ren (G':=κ::G) (fun _ X => .s X) p
  have e : (X.ren (CRen.lift κ fun _ X => .s X)).inst (.var .z) = X := X.inst_z
  have t2 := J.inst (.var .z) t (by simp only [Con.m]; omega) (by rw [e]; omega)
  rwa [e] at t2
/-- λ over a kind. -/
theorem J.lam2 {KA C : Con (κ::G) .st} (p : J m d G E u (.all κ KA.el)) (q : J m d (κ::G) (KA::E.map (Con.wk κ)) r C)
    (h : (Con.all κ (.fn false KA C)).m ≤ m) : J m (d+4) G E (.lam u r) (.all κ (.fn false KA C)) := by
  have h' := h; simp only [Con.m] at h'
  exact .gen (.lam p.open (q.up (Nat.le_refl _) (by omega)) (by simp only [Con.m]; omega)) h
/-- Π over a kind, the result a type. -/
theorem J.pi2 {KA C : Con (κ::G) .st} (p : J m d G E u (.all κ KA.el)) (q : J m d (κ::G) (KA::E.map (Con.wk κ)) r C.el)
    (h : (Con.all κ (.fn false KA C)).el.m ≤ m) : J m (d+5) G E (.pi u r) (Con.all κ (.fn false KA C)).el := by
  have h' := h; simp only [Con.m] at h'
  exact .elall (.gen (.pi p.open (q.up (Nat.le_refl _) (by omega)) (by simp only [Con.m]; omega)) (by simp only [Con.m]; omega)) h
/-- Π from a type into a kind. -/
theorem J.kob {CA : Con G .st} {K : Con (κ::G) .st} (p : J m d G E u CA.el) (q : J m d G (CA::E) r (.all κ K.el))
    (h : (Con.all κ (kob CA K).el).m ≤ m) : J m (d+4) G E (.pi u r) (.all κ (kob CA K).el) := by
  have h' := h; simp only [FiniteTypes.kob,Con.m] at h'
  have p' := (J.ren (G':=κ::G) (fun _ X => .s X) p).up (Nat.le_refl m) (show d+1 ≤ d+2 by omega)
  exact .gen (.pi (A:=CA.wk κ) p' q.open (by simp only [Con.m]; omega)) h
theorem map_wk_wk (E : List (Con G .st)) (c : Kind) : (E.map (Con.wk a)).map (Con.ren (underR (κ:=c))) = (E.map (Con.wk c)).map (Con.wk a) := by
  rw [List.map_map,List.map_map]
  refine List.map_congr_left fun C _ => ?_
  simp only [Function.comp,Con.wk,Con.ren_ren]; rfl
theorem app_vars_m {a b : Kind} : (Con.app (.var (.s .z)) (.var .z) : Con (a::.ar a b::G) b).m = 100*(a.w+b.w)+100*a.w+100 := rfl
/-- Π from a kind into a kind. -/
theorem J.kar {KA : Con (a::G) .st} {K : Con (b::a::G) .st} (p : J m d G E u (.all a KA.el)) (q : J m d (a::G) (KA::E.map (Con.wk a)) r (.all b K.el))
    (h : (Con.all (.ar a b) (kar KA K).el).m ≤ m) (h1 : 100*(a.w+b.w)+100*a.w+100 ≤ m) : J m (d+7) G E (.pi u r) (.all (.ar a b) (kar KA K).el) := by
  have h' := h; simp only [FiniteTypes.kar,Con.m] at h'
  -- the raw domain below two new variables
  have p1 : J m (d+3) (a::.ar a b::G) ((E.map (Con.wk (.ar a b))).map (Con.wk a)) u (KA.ren underR).el := by
    have t := (J.ren (G':=.ar a b::G) (fun _ X => .s X) p).open
    have e : KA.el.ren (CRen.lift a fun _ X => .s X) = (KA.ren (underR (κ:=.ar a b))).el := by
      have : (CRen.lift a fun _ X => .s X : CRen (a::G) (a::.ar a b::G)) = underR := CRen.ext fun κ X => by cases X <;> rfl
      rw [this]; rfl
    exact cast (congrArg (J m (d+3) _ _ u) e) t
  have q1 : J m (d+3) (a::.ar a b::G) (KA.ren underR::(E.map (Con.wk (.ar a b))).map (Con.wk a)) r (K.sub (appS a b)).el := by
    have t := J.ren (G':=a::.ar a b::G) (underR (κ:=.ar a b)) q
    rw [List.map_cons,map_wk_wk] at t
    have e : (K.el.ren (CRen.lift b (underR (κ:=.ar a b)))).inst (.app (.var (.s .z)) (.var .z)) = (K.sub (appS a b)).el := by
      rw [Con.inst,Con.ren_sub]
      have : (fun κ X => CSub.one (.app (.var (.s .z)) (.var .z)) κ (CRen.lift b (underR (κ:=.ar a b)) κ X) : CSub (b::a::G) (a::.ar a b::G)) = appS a b :=
        CSub.ext fun κ X => by cases X with | z => rfl | s X => cases X <;> rfl
      rw [this]; rfl
    have t2 := J.inst (.app (.var (.s .z)) (.var .z)) t h1 (by rw [e]; simp only [Con.m]; omega)
    exact .deep (cast (congrArg (J m (d+1+1) _ _ r) e) t2) (by omega)
  have s1 : J m (d+4) (a::.ar a b::G) _ (.pi u r) (Con.fn false (KA.ren underR) (K.sub (appS a b))).el := .pi p1 q1 (by simp only [Con.m]; omega)
  exact .gen (.elall (.gen s1 (by simp only [Con.m]; omega)) (by simp only [Con.m]; omega)) h
/-- An intersection over kinds is used at D, and the pieces are normalized. -/
theorem J.app2 {KA CB : Con (κ::G) .st} {D : Con G κ} {Cu N : Con G .st} (p : J m d G E r (.all κ (.fn false KA CB))) (q : J m d G E u Cu)
    {n : Nat} (hD : D.m ≤ m) (c1 : Cv n (KA.inst D) Cu) (c2 : Cv n (CB.inst D) N) (h : 2*n+100 ≤ m) : J m (d+3) G E (.app r u) N := by
  have l1 := c1.le; have l2 := c2.le
  exact .app (.conv (.inst D p hD (by simp only [Con.inst,Con.sub,Con.m] at *; omega)) (.mono (.fn false c1 c2) (by omega))) (q.up (Nat.le_refl _) (by omega))
theorem J.cod2 {KA CB : Con (κ::G) .st} {D : Con G κ} {Cu N : Con G .st} (p : J m d G E r (Con.all κ (.fn false KA CB)).el) (q : J m d G E u Cu)
    {n : Nat} (hD : D.m ≤ m) (c1 : Cv n (KA.inst D) Cu) (c2 : Cv n (CB.inst D) N) (h : 4*n+300 ≤ m) : J m (d+4) G E (.cod r u) N.el := by
  have l1 := c1.le; have l2 := c2.le
  have h' := p.le; simp only [Con.m] at h'
  have c := Cv.fn false c1 c2
  exact .cod (.conv (.inst D (.allel p (by simp only [Con.m]; omega)) hD (by simp only [Con.inst,Con.sub,Con.m] at *; omega)) (.mono (.fn true c c) (by omega)))
    (q.up (Nat.le_refl _) (by omega))
end FiniteTypes
