import Erdos1189.DaAssemble
import Erdos1189.DmMinimum

namespace Erdos1189.Dense
open Finset Filter Topology Dc
open scoped Classical
noncomputable section

theorem realize_window (critical : ∀ t : Dc.Data, t.Sound → Critical t.plan) :
    Saturation := by
  intro ε pos small
  obtain ⟨D,b,V,g⟩ := choose_targets pos
  obtain ⟨F,m,sub,tm,shape⟩ := fieldSupply g.good.large
  have u : CanGrow D F := ⟨sub,tm⟩
  let l := V.card + 1
  have hl : 1 ≤ l := Nat.succ_pos _
  have lt : V.card < 2^l := (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self (n:=l))
  have bpos := lt_of_lt_of_le (by decide : 0 < 2) g.bpos
  obtain ⟨f,mk,_,inputs⟩ := dense_inputs hl (show 0 < 1/(4*(b:ℝ)) by positivity)
  refine ⟨D,g.good.large,?_⟩
  filter_upwards [inputs D,u.equip g mk hl lt shape,u.window g pos] with n a e w
  obtain ⟨fixed,massTags,reserve,low,cost,transfer⟩ := a
  obtain ⟨B,G,A,h⟩ := e fixed massTags
  have bound : n^3 ≤ n^(600*D) :=
    Nat.pow_le_pow_right (show 0 < n from h.field.pos) (by have := g.good.large; omega)
  intro k lo hi
  rw [← Nat.cast_pow] at lo hi
  exact (w l f (m n) B G A).build h small cost lo hi reserve (transfer _ bound) critical

end
end Erdos1189.Dense
