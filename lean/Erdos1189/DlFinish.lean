import Erdos1189.DlRealize
import Erdos1189.DlTags
import Erdos1189.DlMarkers

/-! Joint arithmetic input. The markers are fixed before the grid
parameter and the base size before the upper stock. -/
namespace Erdos1189.Dense
open Finset Filter
open scoped Classical
noncomputable section

theorem dense_inputs {l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℕ → Scope, Markers l f ∧ 2 ∉ markers l f ∧ ∀ D : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ p ∈ markers l f, Nat.Prime p ∧ p ≤ n) ∧
      (∀ H : ℕ, n^50 ≤ H → (1-ε)*(H:ℝ) ≤ (((Icc 1 H).filter (dlGood n l f)).card : ℝ)) ∧
      (∀ d : ℕ, d ≤ n^(600*D) →
        ∃ T : Scope, T.card = d ∧ (∀ t ∈ T, t ∣ lowN n (markers l f) ∧ t ≤ n*d) ∧
          (n ≤ d → ∀ q : ℕ, Nat.Prime q → ∀ e : ℕ,
            q^e ∣ lowN n (markers l f) → ∃ t ∈ T, q^e ∣ t)) ∧
      (∃ b : ℕ, b ≤ n^2 ∧ ∀ H : ℕ, n^3 ≤ H → ∀ G : Goods,
        Fits n (markers l f) (lowN n (markers l f)) H G →
        ReadsLow (lowN n (markers l f)) G → Critical (G.map Prod.fst) →
        ∃ A, IsIrreducibleCoveringSet A ∧ A.card = b + G.card ∧ ∀ a ∈ A, a ≤ H) := by
  obtain ⟨f,hm,pr,two,term⟩ := dense_markers hl he
  refine ⟨f,hm,two,fun D => ?_⟩
  filter_upwards [eventually_ge_atTop ((markers l f).sup id),term,
    dense_tags D (markers l f),dense_realize pr two] with n big t a r
  exact ⟨fun p hp => ⟨pr p hp,(le_sup (f:=id) hp).trans big⟩,t,a,r⟩

end
end Erdos1189.Dense
