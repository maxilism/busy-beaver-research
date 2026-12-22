-- maxilism | CC BY 4.0
import FProof

/-! Induction without the induction rule. `isN x` says that x lies in every
    progressive set of numbers. Comprehension gives induction on such x, and
    they are closed under everything below 2^x. -/
set_option autoImplicit false
namespace BBZ.Free
open FiniteTypes FiniteTypes.Lev

variable {q c : Nat} {k t : Lev} {g b : Ctx} {A C : Form g} {Γ Δ : Hyps g}

theorem Refutes.ren (ρ : Ren g b) (p : Refutes Γ) : Refutes (Γ.map (Form.ren ρ)) := by
  obtain ⟨m,p⟩ := p
  refine ⟨m,fun q c W e hc hh hx he t => p W (pull ρ e) hc hh hx (fun _ v => he (ρ v)) ?_⟩
  intro a h
  exact (sat_ren ρ a W e).mp (t _ (List.mem_map.mpr ⟨a,h,rfl⟩))

theorem up_mem (h : A ∈ Γ) : A.up k ∈ more k Γ := List.mem_map.mpr ⟨A,h,rfl⟩

theorem Refutes.skip (p : Refutes (A::Γ)) : Refutes (A::C::Γ) := by
  refine p.thin ?_
  intro D h
  rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  · exact .tail _ (.tail _ h)
theorem Refutes.wk1 (p : Refutes Γ) : Refutes (A::Γ) := p.thin fun _ h => .tail _ h

/-- Prove A as a lemma, then use it. -/
theorem Refutes.have' (a : Refutes (A.neg::Γ)) (p : Refutes (A::Γ)) : Refutes Γ := p.cut a

/-- Use an implication whose premise is present. -/
theorem Refutes.mp (i : Form.imp A C ∈ Γ) (a : A ∈ Γ) (p : Refutes (C::Γ)) : Refutes Γ :=
  branch (A:=A) (C:=.neg C) i (clash (.tail _ a) (.head _)) (dn (.head _) p.skip)

/-- Instantiate a universal statement. -/
theorem Refutes.inst {D : Form (k::g)} (x : V g k) (i : Form.all k D ∈ Γ)
    (p : Refutes (D.atV x::Γ)) : Refutes Γ :=
  useAt (D:=.neg D) x i (dn (A:=D.atV x) (.head _) p.skip)

def zeroIn (X : V g (pwr n)) : Form g :=
  .neg (.ex n (.conj (zeroF .z) (.neg (.mem (.s X) .z))))
def stepIn (X : V g (pwr n)) : Form g :=
  .neg (.ex n (.ex n (.conj (succF (.s .z) .z)
    (.conj (.mem (.s (.s X)) (.s .z)) (.neg (.mem (.s (.s X)) .z))))))
def progF (X : V g (pwr n)) : Form g := .conj (zeroIn X) (stepIn X)
/-- x lies in every set that contains 0 and is closed under successor. -/
def isN (x : VN g) : Form g :=
  .neg (.ex (pwr n) (.conj (progF .z) (.neg (.mem .z (.s x)))))

theorem isN_ren (ρ : Ren g b) (x : VN g) : (isN x).ren ρ = isN (ρ x) := rfl

/-- `A` read at the variable y through a renaming of its parameters. -/
def look (ρ : Ren g b) (y : VN b) : Ren (n::g) b
  | _, .z => y
  | _, .s v => ρ v

/-- What `setDef A` says at y, in any later context. -/
def defAt (A : Form (n::g)) (ρ : Ren (pwr n::g) b) (y : VN b) : Form b :=
  .iffF (.mem (ρ .z) y) (A.ren (look (fun v => ρ (.s v)) y))

theorem Refutes.defs {A : Form (n::g)} {Γ : Hyps b} (ρ : Ren (pwr n::g) b) (y : VN b)
    (d : (setDef A).ren ρ ∈ Γ) (p : Refutes (defAt A ρ y::Γ)) : Refutes Γ := by
  refine inst (D:=(Form.iffF (.mem (.s .z) .z) (A.ren (keepArg n (pwr n)))).ren (lift n ρ)) y d ?_
  obtain ⟨m,p⟩ := p
  refine ⟨m,fun q c W e hc hh hx he t => p W e hc hh hx he (t.tail.add ?_)⟩
  have s := t.head
  have eq : pull (keepArg n (pwr n)) (pull (lift n ρ) (push e (e y))) =
      pull (look (fun v => ρ (.s v)) y) e := by
    funext _ v; cases v <;> rfl
  have key : ∀ (Y : World q c) (e' : Env q c b),
      Sat (((A.ren (keepArg n (pwr n))).ren (lift n ρ)).atV y) Y e' ↔
      Sat (A.ren (look (fun v => ρ (.s v)) y)) Y e' := by
    intro Y e'
    have eq : pull (keepArg n (pwr n)) (pull (lift n ρ) (push e' (e' y))) =
        pull (look (fun v => ρ (.s v)) y) e' := by
      funext _ v; cases v <;> rfl
    rw [sat_atV,sat_ren,sat_ren,sat_ren,eq]
  have rk : rank (((A.ren (keepArg n (pwr n))).ren (lift n ρ)).atV y) =
      rank (A.ren (look (fun v => ρ (.s v)) y)) := by simp [Form.atV]
  change Sat (.iffF (.mem (ρ .z) y) (((A.ren (keepArg n (pwr n))).ren (lift n ρ)).atV y)) W e at s
  simp only [Form.iffF,Form.imp,Sat,rank,key,rk] at s
  simpa only [defAt,Form.iffF,Form.imp,Sat,rank] using s

theorem ren_eq {ρ σ : Ren g b} (h : ∀ {k} (v : V g k), ρ v = σ v) (A : Form g) :
    A.ren ρ = A.ren σ := by
  have e : (@ρ) = (@σ) := by funext k v; exact h v
  rw [e]
theorem ren_ren {l : Ctx} (ρ : Ren g b) (σ : Ren b l) (A : Form g) :
    (A.ren ρ).ren σ = A.ren (fun v => σ (ρ v)) := by
  induction A generalizing b l with
  | ar => rfl
  | mem => rfl
  | neg _ ih => simp only [Form.ren,ih]
  | conj _ _ ia ib => simp only [Form.ren,ia,ib]
  | ex k _ ih =>
    simp only [Form.ren,ih]
    congr 1
    apply ren_eq
    intro _ v; cases v <;> rfl
theorem ren_id (A : Form g) : A.ren (fun v => v) = A := by
  induction A with
  | ar => rfl
  | mem => rfl
  | neg _ ih => simp only [Form.ren,ih]
  | conj _ _ ia ib => simp only [Form.ren,ia,ib]
  | @ex g k A ih =>
    simp only [Form.ren]
    congr 1
    refine (ren_eq ?_ A).trans ih
    intro _ v; cases v <;> rfl

/-- Induction for numbers in N, as a derived rule of the induction-free calculus. -/
theorem Refutes.ind (A : Form (n::g)) (x : VN g) (hx : isN x ∈ Γ) (hn : (A.atV x).neg ∈ Γ)
    (base : Refutes (zeroF .z::A.neg::more n Γ))
    (step : Refutes (succF (.s .z) .z::A.up n::(A.ren (keepArg n n)).neg::more n (more n Γ))) :
    Refutes Γ := by
  apply collect A
  refine useAt (D:=.conj (progF .z) (.neg (.mem .z (.s (.s x))))) .z (.tail _ (up_mem hx)) ?_
  refine branch (A:=progF .z) (C:=.neg (.mem .z (.s x))) (.head _) ?_ ?_
  · refine branch (A:=zeroIn .z) (C:=stepIn .z) (.head _) ?_ ?_
    · refine dn (A:=.ex n (.conj (zeroF .z) (.neg (.mem (.s .z) .z)))) (.head _) ?_
      refine fresh (.head _) ?_
      refine pair (.head _) ?_
      let Q : Form (n::pwr n::g) := A.ren (look (fun v => .s (.s v)) .z)
      refine cut (A:=Q) ?_ ?_
      · refine defs (A:=A) (fun v => .s v) .z
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) ?_
        refine pair (A:=.imp (.mem (.s .z) .z) Q) (C:=.imp Q (.mem (.s .z) .z)) (.head _) ?_
        refine mp (A:=Q) (C:=.mem (.s .z) .z) (.tail _ (.head _))
          (.tail _ (.tail _ (.tail _ (.head _)))) ?_
        exact clash (A:=.mem (.s .z) .z) (.head _)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      · refine (base.ren (lift n (wk (pwr n)))).thin ?_
        intro D' h'
        obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h'
        rcases List.mem_cons.mp hD with rfl|hD
        · exact .tail _ (.head _)
        rcases List.mem_cons.mp hD with rfl|hD
        · have e : A.ren (lift n (wk (pwr n))) = Q := ren_eq (fun v => by cases v <;> rfl) A
          change (A.ren (lift n (wk (pwr n)))).neg ∈ _
          rw [e]; exact .head _
        · obtain ⟨D,h,rfl⟩ := List.mem_map.mp hD
          have e : (D.up n).ren (lift n (wk (pwr n))) = (D.up (pwr n)).up n := by
            rw [Form.up,Form.up,Form.up,ren_ren,ren_ren]; rfl
          rw [e]
          exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (up_mem (up_mem h)))))))))))
    · refine dn (A:=.ex n (.ex n (.conj (succF (.s .z) .z)
        (.conj (.mem (.s (.s .z)) (.s .z)) (.neg (.mem (.s (.s .z)) .z)))))) (.head _) ?_
      refine fresh (.head _) ?_
      refine fresh (.head _) ?_
      refine pair (.head _) ?_
      refine pair (A:=.mem (.s (.s .z)) (.s .z)) (C:=.neg (.mem (.s (.s .z)) .z)) (.tail _ (.head _)) ?_
      let P : Form (n::n::pwr n::g) := A.ren (look (fun v => .s (.s (.s v))) (.s .z))
      let Q : Form (n::n::pwr n::g) := A.ren (look (fun v => .s (.s (.s v))) .z)
      have d : (setDef A).ren (fun v => .s (.s v)) = ((setDef A).up n).up n := by
        rw [Form.up,Form.up,ren_ren]; rfl
      refine defs (A:=A) (fun v => .s (.s v)) (.s .z) (by rw [d]; exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) ?_
      refine pair (A:=.imp (.mem (.s (.s .z)) (.s .z)) P) (C:=.imp P (.mem (.s (.s .z)) (.s .z))) (.head _) ?_
      refine mp (A:=.mem (.s (.s .z)) (.s .z)) (C:=P) (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
      refine cut (A:=Q) ?_ ?_
      · refine defs (A:=A) (fun v => .s (.s v)) .z (by rw [d]; exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) ?_
        refine pair (A:=.imp (.mem (.s (.s .z)) .z) Q) (C:=.imp Q (.mem (.s (.s .z)) .z)) (.head _) ?_
        refine mp (A:=Q) (C:=.mem (.s (.s .z)) .z) (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
        exact clash (A:=.mem (.s (.s .z)) .z) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
      · let ρ : Ren (n::n::g) (n::n::pwr n::g) := lift n (lift n (wk (pwr n)))
        refine (step.ren ρ).thin ?_
        intro D' h'
        obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h'
        rcases List.mem_cons.mp hD with rfl|hD
        · exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        rcases List.mem_cons.mp hD with rfl|hD
        · have e : (A.up n).ren ρ = P := by
            rw [Form.up,ren_ren]; exact ren_eq (fun v => by cases v <;> rfl) A
          rw [e]; exact .tail _ (.head _)
        rcases List.mem_cons.mp hD with rfl|hD
        · have e : (A.ren (keepArg n n)).ren ρ = Q := by
            rw [ren_ren]; exact ren_eq (fun v => by cases v <;> rfl) A
          change ((A.ren (keepArg n n)).ren ρ).neg ∈ _
          rw [e]; exact .head _
        · obtain ⟨D,h2,rfl⟩ := List.mem_map.mp hD
          obtain ⟨D,h,rfl⟩ := List.mem_map.mp h2
          have e : ((D.up n).up n).ren ρ = ((D.up (pwr n)).up n).up n := by
            simp only [Form.up,ren_ren]; rfl
          rw [e]
          exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (up_mem (up_mem (up_mem h)))))))))))))))))))
  · refine dn (A:=.mem .z (.s x)) (.head _) ?_
    refine defs (A:=A) (fun v => v) (.s x) (by rw [ren_id]; exact .tail _ (.tail _ (.tail _ (.head _)))) ?_
    let Q : Form (pwr n::g) := A.ren (look (fun v => .s v) (.s x))
    refine pair (A:=.imp (.mem .z (.s x)) Q) (C:=.imp Q (.mem .z (.s x))) (.head _) ?_
    refine mp (A:=.mem .z (.s x)) (C:=Q) (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
    have e : (A.atV x).up (pwr n) = Q := by
      rw [Form.up,Form.atV,ren_ren]
      exact ren_eq (fun v => by cases v <;> rfl) A
    refine clash (A:=Q) (.head _) ?_
    rw [←e]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (up_mem hn))))))))
end BBZ.Free
