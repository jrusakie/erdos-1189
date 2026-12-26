import Erdos1189.LtCombine
import Erdos1189.LhSums

/-! Uniform exception count using the two finite moments. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset
open scoped Classical

theorem rare : ∃ C : ℕ, ∀ X u : ℕ, 1 ≤ u →
    ((Icc 1 X).filter (fun d => ¬ Ready d (2^(u^10)) (u^24))).card * u^14 ≤ C * X :=
  rare_from_counts moment fee_total

end Erdos1189.Sieved.Meter.Spare
