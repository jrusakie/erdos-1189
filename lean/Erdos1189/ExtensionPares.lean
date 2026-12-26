import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace ExtensionPares
variable {I : Type} [DecidableEq I]
open Finset

-- F is the fraction of surviving words, w bounds the fraction of banned pairs.
theorem extend (F : Finset I → ℚ) (w : I → I → ℚ)
    (base : F ∅ = 1) (pos : ∀ i j, 0 ≤ w i j)
    (small : ∀ (s : Finset I) i, i ∉ s → 4 * (∑ j ∈ s, w i j) ≤ 1)
    (count : ∀ (s : Finset I) i, i ∉ s →
      F s - (∑ j ∈ s, w i j * F (s.erase j)) ≤ F (insert i s))
    (t : Finset I) :
    0 < F t ∧ ∀ j ∈ t, F (t.erase j) ≤ 2 * F t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have step (i : I) (hi : i ∈ t) : 0 < F t ∧ F (t.erase i) ≤ 2 * F t := by
      let s := t.erase i
      have h := ih s (erase_ssubset hi)
      have hn : i ∉ s := notMem_erase i t
      have bound : (∑ j ∈ s, w i j * F (s.erase j)) ≤
          (∑ j ∈ s, w i j) * (2 * F s) := by
        rw [sum_mul]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h.2 j hj) (pos i j)
      have hc := count s i hn
      rw [show insert i s = t from insert_erase hi] at hc
      have hm := mul_le_mul_of_nonneg_right (small s i hn) h.1.le
      change 0 < F t ∧ F s ≤ 2 * F t
      constructor <;> nlinarith [h.1]
    refine ⟨?_,fun i hi => (step i hi).2⟩
    rcases t.eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h,base]; exact zero_lt_one
    · exact (step i hi).1
end ExtensionPares
