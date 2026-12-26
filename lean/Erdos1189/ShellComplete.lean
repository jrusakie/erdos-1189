import Erdos1189.ShellFinal
import Erdos1189.Defect

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}


/-! Compare with the union of labels in actual irreducible families,
even restricting these families to a fixed small fraction of k. -/

def used (k C x : ℕ) : Set ℕ :=
  {d | ∃ S, IsIrreducibleCoveringSet S ∧ d ∈ S ∧ (∀ i ∈ S, i ≤ x) ∧ C*S.card < k}

theorem exact_stock (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ x ≤ (erdos_1189.parts.ii.answer k).1, used k C x = (Hull.stockAt x : Set ℕ) := by
  obtain ⟨B,h⟩ := pointwise_linear
  filter_upwards [whole_cost (B+1) (2*C) (by omega),eventually_ge_atTop 5,
    eventually_gt_atTop (2*C)] with k r a b
  intro x v
  have t := v.trans ((h _ a).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ B)))
  ext d
  constructor
  · rintro ⟨S,g,m,u,_⟩
    exact Hull.covers g u m
  intro e
  have l : d ∈ Hull.labels x := Hull.stock_eq x ▸ (show d ∈ Hull.stockAt x from e)
  obtain ⟨S,g,m,u,f⟩ := Hull.sufficient l
  have s := r x t S (cap_mem g u)
  rw [mul_assoc] at s
  refine ⟨S,g,m,u,?_⟩
  rw [f,Nat.mul_succ]
  omega

theorem actual_saving (q L C : ℕ) : ∀ᶠ k : ℕ in atTop,
    L*(run k).2 < ((used k C (erdos_1189.parts.ii.answer k).1).ncard-q).choose k := by
  filter_upwards [exact_stock C,beats_subsets q L] with k s b
  rw [s _ le_rfl, Set.ncard_coe_finset]
  exact b

end
end Erdos1189.Shell
