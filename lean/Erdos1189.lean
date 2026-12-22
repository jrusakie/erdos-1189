import Erdos1189.Short
import Erdos1189.Sun
import Erdos1189.Weighted

/-!
# Erdős problem 1189

The definitions IsCoveringSet, IsIrreducibleCoveringSet,
irreducibleCount and largestModulus use the conventions of Formal
Conjectures. The answers below use only the coefficient construction.
The logarithmic asymptotic and the growth bounds are in the paper.
-/

namespace Erdos1189
noncomputable section

/-- Exact number at a given size, with value zero for an empty class. -/
theorem erdos_1189_count (k : ℕ) :
    irreducibleCount k = formula k (bound k) := by
  rw [formula_eq]
  exact exact_count k

/-- Both extrema of the largest modulus, under the existence hypothesis. -/
def erdos_1189.parts.ii.answer : ℕ → ℕ × ℕ := formulaExtrema

theorem erdos_1189.parts.ii (k : ℕ)
    (hk : ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k) :
    IsLeast (largestModulus k) (erdos_1189.parts.ii.answer k).1 ∧
      IsGreatest (largestModulus k) (erdos_1189.parts.ii.answer k).2 := by
  unfold erdos_1189.parts.ii.answer
  rw [formulaExtrema_eq]
  exact exact_extrema k hk

/-- Exact reciprocal maximum, with the same empty-class convention. -/
theorem erdos_1189_reciprocal (k : ℕ) :
    maxReciprocalSum k = formulaReciprocal k :=
  exact_reciprocal k

end
end Erdos1189
