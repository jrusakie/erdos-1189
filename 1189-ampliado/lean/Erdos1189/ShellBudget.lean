import Erdos1189.ShellEntropy

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}

/-! The stronger count at the outer level preserves the independent
saving in visits to placements at the inner level. -/

theorem ceiling (a : 5 ≤ k) :
    (erdos_1189.parts.ii.answer k).1 ≤ 3^k := by
  have t := (sharp_maximum k a).2 (answer_least a).1
  refine t.trans ?_
  refine (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k-3))).trans ?_
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem metered : ∃ B C : ℕ, ∀ k : ℕ, 5 ≤ k → ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
    y*y^(16*C+1) ≤ width k →
    expense Hull.fees k * y^(k/16) ≤ B^k * k.factorial := by
  obtain ⟨C,p⟩ := pointwise_linear
  obtain ⟨c,hc⟩ := exists_nat_gt (Real.exp 1)
  let H := C+1
  let L := 2^H * (1280 * 16^H * H * c)
  refine ⟨3*L,H,fun k h y t e l => ?_⟩
  have u := (p _ h).2.trans (Nat.mul_le_mul_right k (Nat.le_succ C))
  have b (x) (s : x ≤ (erdos_1189.parts.ii.answer k).1) (_ : k ≤ (Hull.stockAt x).card) :
      Hull.fees k x * y^(k/16) ≤ L^k * k.factorial :=
    Grid.Stream.one_budget (Hull.bill k x) (Nat.succ_pos _) (s.trans u)
      (by omega) hc.le t e l
  rw [mul_pow,mul_assoc]
  exact (expense_le _ h b).trans (Nat.mul_le_mul_right _ (ceiling h))

theorem savings :
    ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop,
      (expense Hull.fees k * D^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b :=
  Grid.Stream.log_saving _ metered

end
end Erdos1189.Shell
