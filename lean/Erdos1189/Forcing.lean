import Erdos1189.Maximum
import Mathlib.Tactic.IntervalCases

/-! Local obstructions independent of residues. At a tight prime power
either all the available multiples must be present, or none may be. -/
namespace Erdos1189
open Finset
variable {A U : Finset ℕ} {p a d x L : ℕ}

theorem inherited_cost (h : IsIrreducibleCoveringSet A)
    (div : L ∣ period A) : cost L < A.card := by
  have ha := period_ne h.1.1
  have hl := ne_zero_of_dvd_ne_zero ha div
  have sub : L.primeFactors ⊆ (period A).primeFactors :=
    fun _ e => Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp e).1,
      (Nat.mem_primeFactors.mp e).2.1.trans div,ha⟩
  have le := (Nat.factorization_le_iff_dvd hl ha).mpr div
  apply lt_of_le_of_lt _ (simpson h)
  exact (sum_le_sum (fun p _ => Nat.mul_le_mul_right (p-1) (le p))).trans
    (sum_le_sum_of_subset sub)

theorem forced_power (h : IsIrreducibleCoveringSet A)
    (sub : A ⊆ U) (hp : p.Prime) (ha : 0 < a) (dv : p^a ∣ period A)
    (bound : (U.filter (fun m => p^a ∣ m)).card ≤ p) :
    U.filter (fun m => p^a ∣ m) ⊆ A := by
  have low := prime_multiplicity h hp ha dv
  have eq := eq_of_subset_of_card_le (filter_subset_filter (fun m => p^a ∣ m) sub)
    (bound.trans low)
  exact eq ▸ filter_subset _ _

theorem excluded_power (h : IsIrreducibleCoveringSet A)
    (sub : A ⊆ U) (hp : p.Prime) (ha : 0 < a)
    (bound : (U.filter (fun m => p^a ∣ m)).card < p) :
    ¬p^a ∣ period A :=
  fun dv => bound.not_ge ((prime_multiplicity h hp ha dv).trans
    (card_le_card (filter_subset_filter _ sub)))

theorem obstruction (h : IsIrreducibleCoveringSet A)
    (sub : A ⊆ U) (hp : p.Prime) (ha : 0 < a)
    (bound : (U.filter (fun m => p^a ∣ m)).card ≤ p) (dv : p^a ∣ period A) :
    cost (period (U.filter (fun m => p^a ∣ m))) < A.card :=
  inherited_cost h (lcm_dvd fun _ hm => divides_period (forced_power h sub hp ha dv bound hm))

theorem forced_pointwise (h : IsIrreducibleCoveringSet A)
    (sub : A ⊆ U) (hp : p.Prime) (ha : 0 < a)
    (bound : (U.filter (fun m => p^a ∣ m)).card ≤ p)
    (hd : d ∈ A) (dv : p^a ∣ d) :
    U.filter (fun m => p^a ∣ m) ⊆ A :=
  forced_power h sub hp ha (dv.trans (divides_period hd)) bound

end Erdos1189
