import Erdos1189.Sieve

/-!
# Detecting irreducibility after arbitrary reassignment
-/

open Finset
namespace Erdos1189
variable {N : ℕ} {M T : Finset ℕ}

theorem extend_cover (h : IsCoveringSet T) (hM : ∀ m ∈ M, 1 < m)
    (ht : T ⊆ M) : IsCoveringSet M := by
  obtain ⟨a, ha⟩ := h.2
  refine ⟨hM, a, fun z => ?_⟩
  obtain ⟨m, hm, he⟩ := ha z
  exact ⟨m, ht hm, he⟩

theorem irreducible_iff_deletions :
    IsIrreducibleCoveringSet M ↔
      IsCoveringSet M ∧ ∀ m ∈ M, ¬IsCoveringSet (M.erase m) := by
  constructor
  · exact fun h => ⟨h.1, fun _ hm => h.2 _ (erase_ssubset hm)⟩
  · rintro ⟨h, hd⟩
    refine ⟨h, fun T ht hT => ?_⟩
    obtain ⟨m, hm, hmt⟩ := exists_of_ssubset ht
    exact hd m hm (extend_cover hT (fun i hi => h.1 i (mem_erase.mp hi).2)
      (subset_erase.mpr ⟨ht.1, hmt⟩))

theorem sieve_nonneg (N : ℕ) (h : ∀ m ∈ M, 1 < m) : 0 ≤ sieve N M := by
  rw [sieve_eq N h]
  exact Nat.cast_nonneg _

theorem deletion_nonneg (N : ℕ) (h : ∀ m ∈ M, 1 < m) : 0 ≤ deletion N M :=
  sum_nonneg fun _ _ => sieve_nonneg N fun i hi => h i (mem_erase.mp hi).2

theorem test_iff (hN : 0 < N) (h : ∀ m ∈ M, 1 < m) (hd : ∀ m ∈ M, m ∣ N) :
    test N M ↔ IsIrreducibleCoveringSet M := by
  unfold test deletion
  rw [sieve_pos_iff hN h hd, irreducible_iff_deletions,
    sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sieve_nonneg N fun i hi => h i (mem_erase.mp hi).2)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro m
  apply forall_congr'
  intro _
  have he : ∀ i ∈ M.erase m, 1 < i := fun i hi => h i (mem_erase.mp hi).2
  rw [← sieve_pos_iff hN he (fun i hi => hd i (mem_erase.mp hi).2), not_lt]
  exact ⟨fun h0 => h0.le, fun h0 => le_antisymm h0 (sieve_nonneg N he)⟩

theorem zero_implies_zero (hN : 0 < N) (h : ∀ m ∈ M, 1 < m) (hd : ∀ m ∈ M, m ∣ N)
    (hz : sieve N M = 0) : deletion N M = 0 := by
  apply sum_eq_zero
  intro m _
  have he : ∀ i ∈ M.erase m, 1 < i := fun i hi => h i (mem_erase.mp hi).2
  refine le_antisymm (le_of_not_gt fun hp => ?_) (sieve_nonneg N he)
  have hc := (sieve_pos_iff hN he (fun i hi => hd i (mem_erase.mp hi).2)).mp hp
  exact (ne_of_gt ((sieve_pos_iff hN h hd).mpr
    (extend_cover hc h (erase_subset m M)))) hz

theorem sieve_le (N : ℕ) (h : ∀ m ∈ M, 1 < m) :
    sieve N M ≤ (∏ m ∈ M, (m : ℤ)) := by
  rw [sieve_eq N h, ← Nat.cast_prod]
  apply Nat.cast_le.mpr
  have he : Fintype.card (Tuple M) = ∏ m ∈ M, m := by
    unfold Tuple
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact prod_coe_sort M fun m => m
  rw [← he]
  exact card_le_univ _

theorem deletion_le (N : ℕ) (h : ∀ m ∈ M, 1 < m) :
    deletion N M ≤ M.card * (∏ m ∈ M, (m : ℤ)) := by
  have hv : (M.card : ℤ) * (∏ m ∈ M, (m : ℤ)) =
      ∑ _m ∈ M, (∏ m ∈ M, (m : ℤ)) := by rw [sum_const, nsmul_eq_mul]
  rw [hv]
  apply sum_le_sum
  intro m hm
  have he : ∀ i ∈ M.erase m, 1 < i := fun i hi => h i (mem_erase.mp hi).2
  refine (sieve_le N he).trans ?_
  rw [← mul_prod_erase M (fun i : ℕ => (i : ℤ)) hm]
  have hp := (sieve_nonneg N he).trans (sieve_le N he)
  exact le_mul_of_one_le_left hp (by exact_mod_cast (h m hm).le)

end Erdos1189
