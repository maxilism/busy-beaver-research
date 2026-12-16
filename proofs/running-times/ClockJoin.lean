-- maxilism. Original arithmetic checks, CC BY 4.0.
-- These are bridge lemmas. The underlying TM macro costs are separate inputs.
import Std
namespace MoveJoin

def exitCost (a n : Nat) := 2*a+6+n*(2*a+10)
def last (a l : Nat) := exitCost a l + (a+2*l+2)+2
def t16 (U X k C a : Nat) := 1087+U+exitCost X 3 + 6*k+31+C+last a (k+1)
def t17 (U X k C a' D : Nat) := 1214+U+exitCost X 5 + 6*(k+1)+31+C+D+last a' (k+1)

theorem clocks (U X k C a d D : Nat) :
    t17 U X k C (a+d) D = t16 U X k C a + 4*X+153+D+(2*k+5)*d := by
  simp only [t16,t17,last,exitCost,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  grind

theorem strict (U X k C a d D : Nat) (hd : 0 < d) :
    t16 U X k C a + 4*X+153 < t17 U X k C (a+d) D := by
  rw [clocks]; have h : 0 < (2*k+5)*d := Nat.mul_pos (by omega) hd; omega

-- For a node, sum the actual subpath costs plus its own residual. The induction
-- packages finite arity, local work, and remaining depth, without assuming that
-- a repeated proof lemma is traversed only once.
inductive Budget (q : Nat) : Nat → Nat → Prop
| leaf (w : Nat) (hw : w ≤ q) : Budget q 0 w
| node {h w : Nat} (cs : List Nat) (hw : w ≤ q) (hc : cs.length ≤ q)
    (hs : ∀ c ∈ cs, Budget q h c) : Budget q (h+1) (w+cs.sum)

private theorem sumBound (cs : List Nat) (B : Nat) (h : ∀ c ∈ cs, c ≤ B) :
    cs.sum ≤ cs.length * B := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    have hc := h c (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    omega

theorem pathBudget {q h t : Nat} (p : Budget q h t) : t ≤ (q+1)^(h+1) := by
  induction h generalizing t with
  | zero => cases p with | leaf w hw => simpa using Nat.le_trans hw (Nat.le_succ _)
  | succ h ih =>
    cases p with
    | node cs hw hc hs =>
      have hb := sumBound cs ((q+1)^(h+1)) (fun c hc => ih (hs c hc))
      have hm := Nat.mul_le_mul_right ((q+1)^(h+1)) hc
      have hq : q ≤ (q+1)^(h+1) := by
        rw [Nat.pow_succ]
        calc
          q ≤ 1*(q+1) := by simp
          _ ≤ (q+1)^h*(q+1) := Nat.mul_le_mul_right _ (Nat.pow_pos (by omega) (n:=h))
      rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_comm _ q]; omega

#print axioms clocks
#print axioms strict
#print axioms pathBudget
end MoveJoin
