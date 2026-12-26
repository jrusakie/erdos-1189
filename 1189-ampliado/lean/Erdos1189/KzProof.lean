import Erdos1189.KsCharge
import Erdos1189.KcCritical

/-! No oracle or external estimate is assumed. The first bound applies
to the actual minimum. The second uses the exact single-label pool. -/
namespace Erdos1189.Sieved.Rate
open Finset Filter Real Grid Fixed Erdos1189.Dense
open scoped Classical
noncomputable section

theorem realize : Km.Reaches := Ka.reaches fun _ _ h => h.critical

theorem rate : ∃ a : ℕ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
    log k * |((erdos_1189.parts.ii.answer k).1:ℝ)/k - (1-log 2)⁻¹|^a ≤ 1 ∧
    log k * Logarithmic.rho k ^ a ≤ 1 := by
  obtain ⟨a,p,h⟩ := Km.transfer realize
  refine ⟨a,p,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k e t
  have pos := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast t)
  exact ⟨e.1,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Logarithmic.rho_nonneg k)
    (Logarithmic.rho_le k) a) pos).trans e.2⟩

theorem stable (B q L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * (Sieved.search k).2:ℕ):ℝ) <
      (level (finalStock k) (k+q)).card :=
  Logarithmic.stable realize B q L

theorem winning (B q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * (Sieved.search k).2:ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card :=
  Logarithmic.winning realize B q m L

theorem pruned (B q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * (Pruned.search k).1.2:ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card :=
  Logarithmic.pruned realize B q m L

end
end Erdos1189.Sieved.Rate
