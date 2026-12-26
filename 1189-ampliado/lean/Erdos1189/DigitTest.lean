import Erdos1189.DigitGroups

/-! No lists of candidate supports are needed in this certificate
check. Compute binary digits of multiplicities in groups. -/
namespace Erdos1189.Transport
open Finset Grid
variable {U A : Mask} {k x : ℕ} {R Q : Needs} {P N : Collection}

def tally (U : Mask) (R Q : Needs) (k : ℕ) :=
  Digits.run (Digits.groups U (R ∪ Q)) (Nat.log 2 U.card + 1)
    (Digits.groupSize U (Digits.first U (R ∪ Q))) R Q k

theorem tally_eq : tally U R Q k = true ↔ Bands U R Q k := by
  rw [bands_iff,←Digits.compressed]
  apply Digits.run_iff
  exact fun d _ => (card_filter_le U (fun i => Digits.first U (R ∪ Q) i = d)).trans_lt (Nat.lt_pow_succ_log_self (by decide) U.card)

def balanced (U : Mask) (P N : Collection) (k : ℕ) : Prop :=
  ∀ R ∈ reds U N, ∀ Q ∈ blues U P, tally U R Q k = false
instance (U P N k) : Decidable (balanced U P N k) := by unfold balanced; infer_instance

theorem balanced_iff : balanced U P N k ↔ Screen k U P N := by
  rw [←clear_iff]
  simp only [clear,balanced,←tally_eq,Bool.not_eq_true]

theorem compressed_minimum (k x : ℕ) :
    IsLeast (largestModulus k) x ↔ x ∈ largestModulus k ∧
    ∃ P N, Positive k P ∧ Negative N ∧ balanced (pool (x-1)) P N k := by
  simp only [dual_minimum,balanced_iff]

def slots (U : Mask) (P N : Collection) :=
  (∑ C ∈ P, C.card) + ∑ D ∈ N, (U \ D).card

theorem systems_bound (U : Mask) (P N : Collection) :
    (reds U N).card * (blues U P).card ≤ 2 ^ slots U P N := by
  rw [slots,pow_add,mul_comm (reds U N).card]
  exact Nat.mul_le_mul (quotaList_bound P id (blue U))
    (quotaList_bound N (fun D => U \ D) (red U))

theorem types_bound (r : R ∈ reds U N) (q : Q ∈ blues U P) :
    (Digits.groups U (R ∪ Q)).card ≤ 2 ^ (P.card + N.card) := by
  obtain ⟨f,_,rfl⟩ := quotaList_mem.mp r
  obtain ⟨g,_,rfl⟩ := quotaList_mem.mp q
  refine (Digits.groups_bound _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end Erdos1189.Transport
