-- maxilism | CC BY 4.0
import ThirteenFirst
import Heat33b

namespace Thirteen
open SafeL SafeL.HotB SafeL.HotB.RightTime
open TLM TLM.Mirror TLM.Guard TLM.Link.Triad
open F17.Gate F17.Track
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Hot (u : List Nat) (m : Nat) : Prop where
  pos : ∀ x∈u, 0<x
  size : ∃ e n, Drains (stair 11) e n ∧ 2*e.length+1≤u.length
  ending : ∀ l, Exact m (Slim.hot (List.replicate 13 1 ++ [5,1]) (0::l))
    (L 20 (0::l) (enc (fields (u ++ [0])) ++ B ++ enc (List.replicate (u.length+1) .m)))

private def Orbit (u v : List Nat) : Prop :=
  ∃ m, ∀ l, Exact m (Slim.hot (1::u) l) (Slim.hot (1::v) l)

private theorem simulate {w v : Mirror.Word} {n : Nat} (c : Cuts n w v) (h : Legal w) :
    Orbit (vals 0 w) (vals 0 v) := by
  refine BEntry.project Orbit (fun _ => ⟨0, fun _ => .refl _⟩) ?_ ?_ c h
  · intro i j k a b
    obtain ⟨m,e⟩ := a
    obtain ⟨o,f⟩ := b
    exact ⟨m+o, fun l => (e l).join (f l)⟩
  · intro pre ys ok lo ev
    rw [SinglePath.copy_eq]
    exact ⟨_, Slim.exactCut (1::pre) ys ok lo ev⟩

private theorem bareZero (U : List Nat) (j : Nat) (lo : 1 ≤ j)
    (bound : ∀ (i y : Nat), U[i]? = some y → y ≤ i+j) :
    marked (U ++ [0]) j = fields (U ++ [0]) := by
  induction U generalizing j with
  | nil => rfl
  | cons x u ih =>
    have xj := bound 0 x List.getElem?_cons_zero
    have tail : ∀ (i y : Nat), u[i]? = some y → y ≤ i+(j+1) := by
      intro i y e
      have h := bound (i+1) y (by rw [List.getElem?_cons_succ]; exact e)
      omega
    change .s :: (mark x j ++ marked (u ++ [0]) (j+1)) = field x ++ fields (u ++ [0])
    rw [Score.mark_out x j (by omega),ih (j+1) (by omega) tail]
    rfl

theorem hotRun : ∃ u m, Hot u m := by
  obtain ⟨e,run⟩ := legal.drain
  obtain ⟨n,d⟩ := run.drains
  obtain ⟨q,c,a⟩ := BEntry.drain (p:=[]) d legal (.inr (first d))
  have ok : Legal (Link.Tower.block [] (-1) shadow) := by
    change LegalAt 0 (stair 12 ++ [7,12])
    rw [legalAt_append,stairLen,legalAt_cons,legalAt_cons]
    refine ⟨Link.Rail.legalStair _,by decide,by decide,?_⟩
    intro p x b eq
    have h := congrArg List.length eq
    simp at h; omega
  have good := c.legal ok
  have sim := simulate c ok
  rw [BEntry.valsBlock, widths, BEntry.valsGate] at sim
  obtain ⟨m,path⟩ := sim
  let u := 1::vals 0 q
  have pu : ∀ x∈u, 0<x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · decide
    · exact F17.Gate.pos (i:=0) good.prefix _ h
  have ev : q.length%2=0 :=
    BEntry.gateEven (v:=[]) (by rw [List.append_nil]; exact good)
  have len : u.length=q.length+1 := by rw [show u=1::vals 0 q by rfl,List.length_cons,length]
  have bound : ∀ i y, u[i]? = some y → y ≤ i+1 := by
    intro i y hy
    cases i with
    | zero => simp [u] at hy; omega
    | succ j =>
      rw [show u=1::vals 0 q by rfl,List.getElem?_cons_succ] at hy
      have := BEntry.bounded (i:=0) good.prefix j y hy
      omega
  refine ⟨u,m+PickTime.clock u.length u + 2, pu, ?_, ?_⟩
  · unfold shadow at run
    obtain ⟨l,r,_,tail,eq⟩ := run.prefixFull
    obtain ⟨t,w⟩ := tail.drains
    rw [eq,List.length_append,List.length_nil] at a
    exact ⟨r,t,w,by omega⟩
  · intro l
    have z := PickTime.endTime (0::l) u u.length pu (by omega) (Nat.le_refl _)
    rw [Nat.sub_self,bareZero u 1 (by decide) bound] at z
    have path' : Exact m (Slim.hot (List.replicate 13 1 ++ [5,1]) (0::l))
        (Slim.hot (u ++ [u.length]) (0::l)) := path (0::l)
    exact (path'.join z).join (Slim.finalDiff _ _)

#print axioms hotRun
end Thirteen
