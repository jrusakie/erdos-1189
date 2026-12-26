import Erdos1189.LsCode
import Erdos1189.LmSum
import Erdos1189.LmBuild
import Erdos1189.HullBox
import Erdos1189.Path

/-! A generating set is allowed to use arbitrary starting words and
arbitrary maps preserving each congruence, not just permutations. -/
namespace Erdos1189.Sieved.Meter.Symmetry
open Finset Grid Fixed Shell Filter Spare
open scoped Classical
noncomputable section

def Generates (D : Mask) (R : Finset Grid.Choice) : Prop :=
  ∀ b ∈ placements D, ∃ a ∈ R, Moves D a b

variable {X k : ℕ} {D : Mask} {R : Finset Grid.Choice}

theorem generator_cost (v : IsIrreducibleCoveringSet D) (s : ∀ d ∈ D, d ≤ X)
    (t : Generates D R) : (∏ d ∈ D, d) ≤
    R.card * (2^(∑ d ∈ D, bill X d) * (period D)^(Nat.sqrt X)) := by
  have h := representatives v.1.1 s (Y:=placements D) (filter_subset _ _) t
  exact (product_bound v s Subset.rfl).trans
    ((Nat.mul_le_mul_left _ h).trans_eq (by ac_rfl))

theorem factorial_bound :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ D : Mask, IsIrreducibleCoveringSet D →
      (∀ d ∈ D, d ≤ X) → ∀ R, Generates D R →
      (D.card+1).factorial ≤ R.card * 2^(K*X) := by
  obtain ⟨C,c⟩ := linear_bill
  refine ⟨C+256,?_⟩
  filter_upwards [small_period] with X p
  intro D v s R t
  have u : D ⊆ Icc 1 X := fun d m => mem_Icc.mpr ⟨(v.1.1 d m).le,s d m⟩
  have a := (sum_le_sum_of_subset (f:=Spare.bill X) u).trans (c X)
  have w := p D ((Hull.covers v s).trans (Hull.sub _))
  have b : period D ^ X.sqrt ≤ 2^(256*X) := by
    refine (Nat.pow_le_pow_left w _).trans ?_
    rw [←pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sqrt_le _))
  refine (raw_assignments v.1.1 rfl).trans ((generator_cost v s t).trans
    (Nat.mul_le_mul_left _ ?_))
  rw [add_mul,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a) b

end
end Erdos1189.Sieved.Meter.Symmetry
