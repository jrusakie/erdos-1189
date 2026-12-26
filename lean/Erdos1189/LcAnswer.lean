import Erdos1189.LcCount
import Erdos1189.KzProof

/-! The comparison list, the minimum and the rate parameters do not
occur in the search instructions. The same run supplies every field. -/
namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed Transport Direct Filter
open scoped Classical

theorem joint :
    ∃ b : ℕ, 0 < b ∧ ∀ B a q m L R : ℕ, ∀ᶠ k : ℕ in atTop,
      let z := search k
      let v := (live (finalStock k) (k+q) m).card
      (∃ A, z.1.1.1 = some A ∧ IsIrreducibleCoveringSet A ∧
        A.card = k ∧ IsLeast (largestModulus k) (height A)) ∧
      Real.log k ^ B * ((L * z.1.1.2:ℕ):ℝ) < v ∧
      L * k^a * z.1.2 < v ∧
      (k+1).factorial ≤ z.2 * (12*width k)^k ∧
      ((z.1.1.2 + z.2) * R^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b := by
  obtain ⟨b,p,h⟩ := saving
  refine ⟨b,p,fun B a q m L R => ?_⟩
  filter_upwards [eventually_ge_atTop 5,Rate.pruned B q m L,
    Pruned.failed_saving a q m L,literal,h R] with k l u f t c
  refine ⟨returns l,?_,?_,t,c⟩
  · rw [same]
    exact u
  · rw [same]
    exact f

end Erdos1189.Sieved.Meter
