import Erdos1189.LuAnswer
import Erdos1189.KzAnswer
import Erdos1189.DcAnchors
import Erdos1189.JfBound
import Erdos1189.IeAnswer
import Erdos1189.HiAnswer
import Erdos1189.GcAnswer
import Erdos1189.FqAnswer
import Erdos1189.FrLiteral
import Erdos1189.ShellComplete
import Erdos1189.ShellFinal
import Erdos1189.ShellBudget
import Erdos1189.FlagBound
import Erdos1189.DeficitCore
import Erdos1189.RotationAnswer
import Erdos1189.PackedJoint
import Erdos1189.OrbitWitness
import Erdos1189.BuildPoint
import Erdos1189.GapFormula
import Erdos1189.SignalChoose
import Erdos1189.DialSigned
import Erdos1189.WidthRule
import Erdos1189.ProfilePair
import Erdos1189.TapeDepth
import Erdos1189.SweepCertificate
import Erdos1189.EarlyCriterion
import Erdos1189.FlagFailure
import Erdos1189.PrimeAnswer
import Erdos1189.PlacementDecode
import Erdos1189.PlacementRank
import Erdos1189.FibreSpace
import Erdos1189.LowerSix
import Erdos1189.SignedMinimum
import Erdos1189.Unbranched
import Erdos1189.DiagonalValue
import Erdos1189.SunGap
import Erdos1189.LinearAnswer
import Erdos1189.EncodedGrid
import Erdos1189.BinCost
import Erdos1189.LogSaving
import Erdos1189.TileValue
import Erdos1189.SecondOrder
import Erdos1189.AllHeaders
import Erdos1189.Headings
import Erdos1189.RefinedLower
import Erdos1189.CutTraps
import Erdos1189.Resolve
import Erdos1189.HeavySet
import Erdos1189.OutputSize
import Erdos1189.SixBasis
import Erdos1189.Rational
import Erdos1189.Mutations
import Erdos1189.ScalarSize
import Erdos1189.Algebraic
import Erdos1189.Premature
import Erdos1189.Adaptive
import Erdos1189.Defect
import Erdos1189.Single
import Erdos1189.Decision
import Erdos1189.Height
import Erdos1189.Equivalent
import Erdos1189.Fresh
import Erdos1189.Sun
import Erdos1189.Short
import Erdos1189.Weighted

/-! Erdős 1189. The pointwise rule for (ii) is in Decision.
For comparison we keep the earlier identities separate. -/
namespace Erdos1189
noncomputable section

theorem erdos_1189_count (k : ℕ) :
    irreducibleCount k = formula k (bound k) := by
  rw [formula_eq]
  exact exact_count k

theorem coefficient_extrema (k : ℕ)
    (hk : ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k) :
    IsLeast (largestModulus k) (formulaExtrema k).1 ∧
      IsGreatest (largestModulus k) (formulaExtrema k).2 := by
  rw [formulaExtrema_eq]
  exact exact_extrema k hk

theorem erdos_1189_reciprocal (k : ℕ) :
    maxReciprocalSum k = formulaReciprocal k :=
  exact_reciprocal k

end
end Erdos1189
