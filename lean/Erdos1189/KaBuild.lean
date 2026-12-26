import Erdos1189.KaSound
import Erdos1189.KlData

/-! No change in selector rows while varying the total. The lower
period is read through the selection link L,H including after any
adjustment. The proof uses the arbitrary-marking direction of
criticality through the lower and upper transfer. -/
namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {s : Selector} {d : Choice} {ε : ℝ} {k : ℕ}

def control (r : Rig) (s : Selector) := s.stock (r.activeData r.z.star)

theorem Placed.small (h : r.Placed s) : r.Small (r.control s) :=
  (h.located r.z.star).bill

theorem Placed.readers (h : r.Placed s) (d : Choice) :
    ∃ S, r.z.n ≤ (r.side (r.control s) d).count S := by
  let S : Scope := {s.L,s.H}
  have eq : (block S (s.H-1)).count S = s.H-1 := Multiset.count_replicate_self ..
  have e : r.z.n < s.H := (h.H.site (by have := h.good.ge; omega)).2.1
  refine ⟨S,?_⟩
  simp only [side,control,Selector.stock,Selector.switches,Multiset.count_add]
  unfold S at eq ⊢
  omega

theorem active_plan_eq (r : Rig) (s : Selector) (d : Choice) :
    s.plan (r.activeData d) =
      r.side (r.control s) d + (r.z.allGoods d).map Prod.fst := by
  simp only [Layout.allGoods,rowsum_map]
  rfl

theorem Placed.realize (h : r.Placed s) (w : r.Window ε) (u : ε < 1 / 100000000)
    (lo : (1-Real.log 2 - 2*ε)*(r.z.height:ℝ) ≤ (k:ℝ))
    (hi : (k:ℝ) ≤ (1-Real.log 2 - ε)*(r.z.height:ℝ))
    (stock : Reserve r.z.n r.z.M r.z.height) (tr : Kl.Lower r.z.n r.z.M)
    (critical : ∀ t a, Kc.Sound t a → Critical (a.plan t)) :
    ∃ A, IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ x ∈ A, x ≤ r.z.height := by
  obtain ⟨low,l,build⟩ := tr
  obtain ⟨d,a,e⟩ := h.good.choose w u h.small l lo hi
  obtain ⟨G,eq,fit,read⟩ := a.fit.merge (a.afford h.small) stock (h.readers d)
  have c := critical _ _ (a.sound h)
  rw [active_plan_eq,←eq] at c
  have above : r.z.n^3 ≤ r.z.height := Nat.pow_le_pow_right h.good.field.pos (by
    have := h.good.ge; omega)
  obtain ⟨A,ok,cost,b⟩ := build _ above G fit read c
  have y := congrArg Multiset.card eq
  rw [Multiset.card_map,Multiset.card_add,Multiset.card_map,a.fit.cost] at y
  exact ⟨A,ok,(cost.trans (congrArg (low+·) y)).trans e,b⟩

end Rig
end
end Erdos1189.Dense
