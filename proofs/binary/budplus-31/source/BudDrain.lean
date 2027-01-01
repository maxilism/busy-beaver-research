-- maxilism | CC BY 4.0
import B33Path
import BudSquare
import Positive
namespace Bud
open TLM TLM.Guard TLM.Mirror TLM.Link.Triad F17.Track F17.Gate
set_option autoImplicit false
set_option maxHeartbeats 1300000

def shadow : Mirror.Word := [-1,0,1,0,3,4]
theorem first {e : List E} {n : Nat} (d : Drains shadow e n) :
    3 ≤ n ∧ ∃ b l, e=.Z b::l := by
  obtain ⟨i,rfl,d₁⟩ := d.nextEmpty (.cut [-1,0,1] [0,3] (by decide) (by decide))
  obtain ⟨j,rfl,d₂⟩ := d₁.nextEmpty (.cut [-1,0,1,0] [3,0] (by decide) (by decide))
  obtain ⟨k,l,rfl,h,_⟩ := d₂.next (.zero [-1,0,1,0,3,0,3])
  exact ⟨by omega,_,l,h⟩

structure Finish (u : List Nat) : Prop where
  pos : ∀ x∈u, 0<x
  even : u.length%2=0
  bound : ∀ i y, u[i]? = some y → y ≤ i+1
  size : 9≤u.length
  path : SinglePath.Chain [1,1,1,1,3,1,1] (u++[u.length+1])
  events : ∃ e n, Drains shadow e n ∧ n+6≤u.length ∧ 2*e.length≤u.length ∧ e.length * e.length ≤ SafeL.Score.sum u

theorem drain : ∃ u, Finish u := by
  have legal : Legal shadow := legal_sound (by decide)
  obtain ⟨e,run⟩ := legal.drain
  obtain ⟨n,d⟩ := run.drains
  obtain ⟨small,z⟩ := first d
  obtain ⟨q,c,a,mass⟩ := massDrain (p:=[]) d legal (.inr z)
  have ok : Legal (Link.Tower.block [] (-1) shadow) := legal_sound (by decide)
  have h := c.legal ok
  have path := BEntry.Raw.route c ok
  rw [BEntry.valsGate] at path
  have big := c.width
  simp only [Link.Tower.block,List.length_nil,List.length_append,List.length_singleton,
    Link.Tower.up,List.length_map,show shadow.length=6 by rfl] at big
  have even : q.length%2=0 := BEntry.gateEven (v:=[]) (by rw [List.append_nil]; exact h)
  refine ⟨vals 0 q, pos (i:=0) h.prefix, by rw [length];exact even,
    ?_, by rw [length]; omega, SinglePath.convert path, e,n,d, ?_⟩
  · intro i y p
    have v := BEntry.bounded (i:=0) h.prefix i y p
    all_goals omega
  · refine ⟨?_,?_,by simpa only [show amount [] = 0 from rfl,List.length_nil,Nat.zero_add] using mass⟩
    all_goals rw [length]
    all_goals simp only [List.length_nil] at a
    all_goals omega
#print axioms drain
end Bud
