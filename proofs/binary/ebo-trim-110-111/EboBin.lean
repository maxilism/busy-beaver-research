-- maxilism | CC BY 4.0
/-
  EboBin.lean — Mechanical Lean 4.36.0 verification (zero external imports, zero sorry, standard axioms only):
    EBO-BIN / EBO-TRIM (EBO = psi_0(I) = PTO(Delta^1_2-CA_0 + BI)):
      - Theorem `ebo_bin_order_iso`        : ecmp x y = lexCmp (eboToBin x) (eboToBin y)
      - Theorem `ebo_bin_injective`        : eboToBin x = eboToBin y → x = y
      - Theorem `ebo_bin_balanced`         : 2 * countTrue (eboToBin x) = countFalse (eboToBin x)
      - Theorem `zero_uM_lockstep_compare` :
          lockstepCmp (eboToBin u ++ false :: tail) (eboToBin v ++ [true]) = ecmp u v
-/

namespace EboBin

-- =============================================================================
-- 1. Bitwise Lexicographic Comparison on List Bool (false = 'C' < true = 'O')
-- =============================================================================

def cmpBool (a b : Bool) : Ordering :=
  match a, b with
  | false, false => .eq
  | false, true  => .lt
  | true,  false => .gt
  | true,  true  => .eq

def lexCmp : List Bool → List Bool → Ordering
  | [],      []      => .eq
  | [],      _ :: _  => .lt
  | _ :: _,  []      => .gt
  | a :: as, b :: bs =>
    match cmpBool a b with
    | .eq => lexCmp as bs
    | o   => o

theorem lexCmp_eq_iff (xs ys : List Bool) : lexCmp xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lexCmp]
  | cons a as ih =>
    cases ys with
    | nil => simp [lexCmp]
    | cons b bs => cases a <;> cases b <;> simp [lexCmp, cmpBool, ih]

def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => countTrue xs + 1
  | false :: xs => countTrue xs

def countFalse : List Bool → Nat
  | [] => 0
  | true :: xs => countFalse xs
  | false :: xs => countFalse xs + 1

theorem countTrue_append (xs ys : List Bool) :
    countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
  induction xs with
  | nil => simp [countTrue]
  | cons a as ih => cases a <;> simp [countTrue, ih] <;> omega

theorem countFalse_append (xs ys : List Bool) :
    countFalse (xs ++ ys) = countFalse xs + countFalse ys := by
  induction xs with
  | nil => simp [countFalse]
  | cons a as ih => cases a <;> simp [countFalse, ih] <;> omega

-- =============================================================================
-- 2. Extended Buchholz Terms `EOrd` (EBO-BIN / EBO-TRIM)
-- =============================================================================

mutual
  inductive ETerm where
    | D (u a : EOrd) : ETerm
    deriving Repr, DecidableEq

  inductive EOrd where
    | zero : EOrd
    | cons (t : ETerm) (rest : EOrd) : EOrd
    deriving Repr, DecidableEq
end

mutual
  def ecmpTerm : ETerm → ETerm → Ordering
    | .D u1 a1, .D u2 a2 =>
      match ecmp u1 u2 with
      | .eq => ecmp a1 a2
      | o   => o

  def ecmp : EOrd → EOrd → Ordering
    | .zero,       .zero       => .eq
    | .zero,       .cons _ _   => .lt
    | .cons _ _,   .zero       => .gt
    | .cons t1 r1, .cons t2 r2 =>
      match ecmpTerm t1 t2 with
      | .eq => ecmp r1 r2
      | o   => o
end

mutual
  def eboTermToBin : ETerm → List Bool
    | .D u a => true :: (eboToBin u ++ (false :: (eboToBin a ++ [false])))

  def eboToBin : EOrd → List Bool
    | .zero     => []
    | .cons t r => eboTermToBin t ++ eboToBin r
end

-- KEY MASTER LEMMA: Prefix-Free Lexicographic Comparison with delimiter `false :: s`.
mutual
  theorem lexCmp_eboTerm_append (t1 t2 : ETerm) (s1 s2 : List Bool) :
      lexCmp (eboTermToBin t1 ++ s1) (eboTermToBin t2 ++ s2) =
        match ecmpTerm t1 t2 with
        | .eq => lexCmp s1 s2
        | o   => o := by
    cases t1 with | D u1 a1 =>
    cases t2 with | D u2 a2 =>
      simp only [eboTermToBin, List.cons_append, List.append_assoc, List.nil_append,
                 lexCmp, cmpBool, ecmpTerm]
      rw [lexCmp_ebo_false_append u1 u2 (eboToBin a1 ++ false :: s1) (eboToBin a2 ++ false :: s2)]
      cases ecmp u1 u2 with
      | lt => rfl
      | gt => rfl
      | eq => exact lexCmp_ebo_false_append a1 a2 s1 s2

  theorem lexCmp_ebo_false_append (x y : EOrd) (s1 s2 : List Bool) :
      lexCmp (eboToBin x ++ false :: s1) (eboToBin y ++ false :: s2) =
        match ecmp x y with
        | .eq => lexCmp s1 s2
        | o   => o := by
    cases x with
    | zero =>
      cases y with
      | zero => simp [eboToBin, ecmp, lexCmp, cmpBool]
      | cons ty ry =>
        cases ty with | D uy ay =>
        simp [eboToBin, eboTermToBin, ecmp, lexCmp, cmpBool]
    | cons tx rx =>
      cases y with
      | zero =>
        cases tx with | D ux ax =>
        simp [eboToBin, eboTermToBin, ecmp, lexCmp, cmpBool]
      | cons ty ry =>
        simp only [eboToBin, List.append_assoc, ecmp]
        rw [lexCmp_eboTerm_append tx ty (eboToBin rx ++ false :: s1) (eboToBin ry ++ false :: s2)]
        cases ecmpTerm tx ty with
        | lt => rfl
        | gt => rfl
        | eq => exact lexCmp_ebo_false_append rx ry s1 s2
end

-- THEOREM 1: Exact Bitwise Lexicographic Order Isomorphism for EBO-BIN.
theorem ebo_bin_order_iso (x y : EOrd) :
    ecmp x y = lexCmp (eboToBin x) (eboToBin y) := by
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | cons ty ry =>
      cases ty with | D uy ay =>
      simp [eboToBin, eboTermToBin, ecmp, lexCmp]
  | cons tx rx =>
    cases y with
    | zero =>
      cases tx with | D ux ax =>
      simp [eboToBin, eboTermToBin, ecmp, lexCmp]
    | cons ty ry =>
      simp only [eboToBin, ecmp]
      rw [lexCmp_eboTerm_append tx ty (eboToBin rx) (eboToBin ry)]
      cases ecmpTerm tx ty with
      | lt => rfl
      | gt => rfl
      | eq => exact ebo_bin_order_iso rx ry

mutual
  theorem ecmpTerm_eq_iff (t1 t2 : ETerm) : ecmpTerm t1 t2 = .eq ↔ t1 = t2 := by
    cases t1 with | D u1 a1 =>
    cases t2 with | D u2 a2 =>
      simp only [ecmpTerm]
      have ihu := ecmp_eq_iff u1 u2
      have iha := ecmp_eq_iff a1 a2
      cases h1 : ecmp u1 u2 with
      | lt =>
        constructor
        · intro h; contradiction
        · intro h; cases h; have h2 := ihu.mpr rfl; rw [h1] at h2; contradiction
      | gt =>
        constructor
        · intro h; contradiction
        · intro h; cases h; have h2 := ihu.mpr rfl; rw [h1] at h2; contradiction
      | eq =>
        have hu : u1 = u2 := ihu.mp h1
        subst hu
        constructor
        · intro h; have ha := iha.mp h; subst ha; rfl
        · intro h; cases h; exact iha.mpr rfl

  theorem ecmp_eq_iff (x y : EOrd) : ecmp x y = .eq ↔ x = y := by
    cases x with
    | zero => cases y <;> simp [ecmp]
    | cons t1 r1 =>
      cases y with
      | zero => simp [ecmp]
      | cons t2 r2 =>
        simp only [ecmp]
        have iht := ecmpTerm_eq_iff t1 t2
        have ihr := ecmp_eq_iff r1 r2
        cases h1 : ecmpTerm t1 t2 with
        | lt =>
          constructor
          · intro h; contradiction
          · intro h; cases h; have h2 := iht.mpr rfl; rw [h1] at h2; contradiction
        | gt =>
          constructor
          · intro h; contradiction
          · intro h; cases h; have h2 := iht.mpr rfl; rw [h1] at h2; contradiction
        | eq =>
          have ht : t1 = t2 := iht.mp h1
          subst ht
          constructor
          · intro h; have hr := ihr.mp h; subst hr; rfl
          · intro h; cases h; exact ihr.mpr rfl
end

-- THEOREM 2: Bijective / Injective binary codec.
theorem ebo_bin_injective (x y : EOrd) (h : eboToBin x = eboToBin y) : x = y := by
  have hlex : lexCmp (eboToBin x) (eboToBin y) = .eq := (lexCmp_eq_iff _ _).mpr h
  rw [← ebo_bin_order_iso] at hlex
  exact (ecmp_eq_iff x y).mp hlex

-- THEOREM 3: Exact `#C == 2 * #O` Balance Theorem (proving `EBO-TRIM`'s `rstrip('C')` is lossless).
mutual
  theorem eboTerm_balanced (t : ETerm) :
      2 * countTrue (eboTermToBin t) = countFalse (eboTermToBin t) := by
    cases t with | D u a =>
      have ihu := ebo_bin_balanced u
      have iha := ebo_bin_balanced a
      simp [eboTermToBin, countTrue, countFalse, countTrue_append, countFalse_append]
      omega

  theorem ebo_bin_balanced (x : EOrd) :
      2 * countTrue (eboToBin x) = countFalse (eboToBin x) := by
    cases x with
    | zero => rfl
    | cons t r =>
      have iht := eboTerm_balanced t
      have ihr := ebo_bin_balanced r
      simp [eboToBin, countTrue_append, countFalse_append]
      omega
end

-- THEOREM 4: Zero-u_M Lockstep Compare Theorem (EXACTLY what EBO-TRIM's Phase 3 TM executes).
def lockstepCmp : List Bool → List Bool → Ordering
  | false :: _, [true]  => .eq
  | true  :: _, [true]  => .gt
  | a :: as,    b :: bs =>
    match cmpBool a b with
    | .eq => lockstepCmp as bs
    | o   => o
  | _, _ => .eq

theorem lockstepCmp_step (a b : Bool) (as bs : List Bool) (hbs : bs ≠ []) :
    lockstepCmp (a :: as) (b :: bs) =
      match cmpBool a b with
      | .eq => lockstepCmp as bs
      | o   => o := by
  cases bs with
  | nil => contradiction
  | cons _ _ => cases a <;> cases b <;> rfl

mutual
  theorem lockstepCmp_eboTerm_append (t1 t2 : ETerm) (s1 s2 : List Bool) (hs2 : s2 ≠ []) :
      lockstepCmp (eboTermToBin t1 ++ s1) (eboTermToBin t2 ++ s2) =
        match ecmpTerm t1 t2 with
        | .eq => lockstepCmp s1 s2
        | o   => o := by
    cases t1 with | D u1 a1 =>
    cases t2 with | D u2 a2 =>
      simp only [eboTermToBin, List.cons_append, List.append_assoc, List.nil_append, ecmpTerm]
      have hne1 : eboToBin u2 ++ false :: (eboToBin a2 ++ false :: s2) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      rw [lockstepCmp_step true true _ _ hne1]
      simp only [cmpBool]
      have hne2 : eboToBin a2 ++ false :: s2 ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      rw [lockstepCmp_ebo_false_append u1 u2 (eboToBin a1 ++ false :: s1) (eboToBin a2 ++ false :: s2) hne2]
      cases ecmp u1 u2 with
      | lt => rfl
      | gt => rfl
      | eq => exact lockstepCmp_ebo_false_append a1 a2 s1 s2 hs2

  theorem lockstepCmp_ebo_false_append (x y : EOrd) (s1 s2 : List Bool) (hs2 : s2 ≠ []) :
      lockstepCmp (eboToBin x ++ false :: s1) (eboToBin y ++ false :: s2) =
        match ecmp x y with
        | .eq => lockstepCmp s1 s2
        | o   => o := by
    cases x with
    | zero =>
      cases y with
      | zero =>
        simp only [eboToBin, List.nil_append, ecmp]
        rw [lockstepCmp_step false false s1 s2 hs2]
        rfl
      | cons ty ry =>
        cases ty with | D uy ay =>
        simp only [eboToBin, eboTermToBin, List.nil_append, List.cons_append, List.append_assoc, ecmp]
        have hne : eboToBin uy ++ false :: (eboToBin ay ++ false :: (eboToBin ry ++ false :: s2)) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this
        rw [lockstepCmp_step false true _ _ hne]
        rfl
    | cons tx rx =>
      cases y with
      | zero =>
        cases tx with | D ux ax =>
        simp only [eboToBin, eboTermToBin, List.nil_append, List.cons_append, List.append_assoc, ecmp]
        rw [lockstepCmp_step true false _ s2 hs2]
        rfl
      | cons ty ry =>
        simp only [eboToBin, List.append_assoc, ecmp]
        have hne : eboToBin ry ++ false :: s2 ≠ [] := by
          intro h; have := congrArg List.length h; simp at this
        rw [lockstepCmp_eboTerm_append tx ty (eboToBin rx ++ false :: s1) (eboToBin ry ++ false :: s2) hne]
        cases ecmpTerm tx ty with
        | lt => rfl
        | gt => rfl
        | eq => exact lockstepCmp_ebo_false_append rx ry s1 s2 hs2
end

theorem zero_uM_lockstep_compare (u v : EOrd) (tail : List Bool) :
    lockstepCmp (eboToBin u ++ false :: tail) (eboToBin v ++ [true]) = ecmp u v := by
  cases u with
  | zero =>
    cases v with
    | zero => rfl
    | cons tv rv =>
      cases tv with | D uv av =>
      simp only [eboToBin, eboTermToBin, List.nil_append, List.cons_append, List.append_assoc, ecmp]
      have hne : eboToBin uv ++ false :: (eboToBin av ++ false :: (eboToBin rv ++ [true])) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      rw [lockstepCmp_step false true _ _ hne]
      rfl
  | cons tu ru =>
    cases v with
    | zero =>
      cases tu with | D uu au =>
      simp [eboToBin, eboTermToBin, ecmp, lockstepCmp]
    | cons tv rv =>
      simp only [eboToBin, List.append_assoc, ecmp]
      have hne : eboToBin rv ++ [true] ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      rw [lockstepCmp_eboTerm_append tu tv (eboToBin ru ++ false :: tail) (eboToBin rv ++ [true]) hne]
      cases ecmpTerm tu tv with
      | lt => rfl
      | gt => rfl
      | eq => exact zero_uM_lockstep_compare ru rv tail

end EboBin

#print axioms EboBin.ebo_bin_order_iso
#print axioms EboBin.ebo_bin_injective
#print axioms EboBin.ebo_bin_balanced
#print axioms EboBin.zero_uM_lockstep_compare
