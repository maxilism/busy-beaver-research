-- maxilism | CC BY 4.0 for original contributions
-- Free Return, calculus and proof extraction: hzyhhzy. The d1 rule: maxilism.
import Reverse397
/- The head of a saved table remains available on a return. -/
set_option autoImplicit false
namespace BBZ.DOne.Rev
open Driver
variable {o n k : Nat} {T A : Tab} {t : Row}

/-- Nonempty and the first row satisfies `P`. -/
inductive Begins (P : Row → Prop) : Tab → Prop where
  | cons {u U} : P u → Begins P (u::U)

theorem Begins.append {P : Row → Prop} (b : Begins P T) (A : Tab) : Begins P (T++A) := by
  cases b with | cons h => exact .cons h

theorem Begins.first {P : Row → Prop} (b : Begins P (t::A)) : P t := by
  cases b; assumption

/-- We need only the empty saved prefix. -/
inductive Heads : Tab → Prop where
  | mk {U} : Begins (fun u => u.src = []) U → (∀ u ∈ U, u.src ≠ [] → Heads u.src) → Heads U

theorem Heads.front (p : Heads T) : Begins (fun u => u.src = []) T := by cases p; assumption

theorem Heads.src (p : Heads T) (e : t ∈ T) (l : t.src ≠ []) : Heads t.src := by
  cases p with | mk _ a => exact a _ e l

theorem Heads.start (k : Nat) : Heads (put k []) := by
  refine .mk (.cons rfl) ?_
  intro u b l
  cases List.mem_singleton.mp b; exact (l rfl).elim

theorem Heads.grow (p : Heads T) (k : Nat) : Heads (put k T) := by
  refine .mk (p.front.append _) ?_
  intro u b l
  rcases List.mem_append.mp b with e|e
  · exact p.src e l
  cases List.mem_singleton.mp e; exact p

theorem Heads.ret (p : Heads T) (e : t ∈ T) (o n : Nat) : Heads (ret o n T t) := by
  unfold Rev.ret glue
  constructor
  · by_cases l : t.src=[]
    · rw [l,List.nil_append]; cases p.front with | cons b => exact .cons b
    · exact (p.src e l).front.append _
  intro v b l
  rcases List.mem_append.mp b with m|m
  · exact (p.src e (List.ne_nil_of_mem m)).src m l
  obtain ⟨u,z,rfl⟩ := List.mem_map.mp m
  exact p.src (t:=u) z l

def Blocked (o : Nat) (t : Row) := 2 * birth o (lev o t.k) ≤ t.f (birth o (lev o t.k))

/-- Even at first startup (before fuel), a copied accepting head with
    no saved prefix must reject. Nothing is required of later gates. -/
theorem head_blocks (hn : 2 ≤ n) (a : t.f (birth o (lev o t.k)) = birth o (lev o t.k))
    (q : t.src = []) : Blocked o (t.shift (rename o n (sh o t) (birth o (lev o t.k)))) := by
  change 2 * birth o (lev o t.k) ≤ rename o n (sh o t) (birth o (lev o t.k))
    (t.f (birth o (lev o t.k)))
  rw [a, rename, sh_src, q, shade_nil, List.foldl_nil, ite_eq_right (Nat.lt_irrefl _)]
  exact Nat.mul_le_mul_right _ hn

theorem coldHead (hn : 2 ≤ n) (a : t.f (birth o (lev o t.k)) = birth o (lev o t.k))
    (q : t.src = []) : Begins (Blocked o) (ret o n (t::A) t) := by
  unfold ret glue
  rw [q,List.nil_append]; exact .cons (head_blocks hn a q)

#print axioms Heads.ret
#print axioms coldHead
end BBZ.DOne.Rev
