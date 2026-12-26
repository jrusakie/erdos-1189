import Erdos1189.DmGrowing

/-! Trim all required bands simultaneously to exact powers. -/
namespace Erdos1189.Dense
open Finset Filter Topology Early
open scoped Classical
noncomputable section

theorem fieldSupply {D : ℕ} (hD : 100 ≤ D) :
    ∃ (F : ℕ → ℕ → Scope) (m : ℕ → ℕ → ℕ),
      (∀ n i, F n i ⊆ band n i) ∧
      (∀ i : ℕ, 0 < i → i+1 ≤ 300*D →
        Tendsto (fun n => ∑ p ∈ F n i, (p:ℝ)⁻¹) atTop (𝓝 (mass i))) ∧
      (∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 0 < i → i+1 ≤ 300*D →
        (F n i).card = m n i ^ (600*D) ∧ 0 < m n i ∧ m n i ≤ n) := by
  have t : 0 < 600*D := by omega
  refine ⟨kept (600*D),baseSize (600*D),fun n i => first_subset (base_pow t n i),
    fun _ h _ => kept_limit h t,?_⟩
  have v : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Ico 1 (300*D), 0 < baseSize (600*D) n i :=
    (eventually_all_finset _).mpr fun i h =>
      (base_top (mem_Ico.mp h).1 t).eventually (eventually_gt_atTop 0)
  filter_upwards [v,eventually_gt_atTop 0] with n y u
  intro i h g
  exact ⟨first_card (base_pow t n i),y i (mem_Ico.mpr ⟨h,g⟩),base_le (by omega) u⟩

end
end Erdos1189.Dense
