import Erdos1189.HaData
import Erdos1189.PeriodScale

/-! In a stable set, reserve p users of the highest power of each
prime p. These same users witness every lower multiplicity threshold
for p, even if all the other labels are removed. -/
namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

variable {D P : Mask} {p : ℕ}

private theorem highest_users (h : Stable D) (v : ∀ d ∈ D, 1 < d)
    (hp : p ∈ (period D).primeFactors) :
    p ≤ (D.filter fun i => p^(period D).factorization p ∣ i).card := by
  obtain ⟨d,hd,m,eq⟩ := power_witness v hp
  have w : d ∈ Profile.peel D := (le_of_eq (show D = Profile.peel D from h)) hd
  rw [eq]
  exact (mem_filter.mp w).2 p m

private theorem reserve (h : Stable D) (v : ∀ d ∈ D, 1 < d)
    (sub : P ⊆ (period D).primeFactors) :
    ∃ A ⊆ D, A.card ≤ ∑ p ∈ P, p ∧
      ∀ p ∈ P, p ≤ (A.filter fun i => p^(period D).factorization p ∣ i).card := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp⟩
  | insert p P hp ih =>
    obtain ⟨A,ha,c,g⟩ := ih ((subset_insert p P).trans sub)
    obtain ⟨B,hb⟩ := powersetCard_nonempty.mpr (highest_users h v (sub (mem_insert_self p P)))
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
    refine ⟨B ∪ A,union_subset (sb.trans (filter_subset _ _)) ha,?_,?_⟩
    · rw [sum_insert hp]
      exact (card_union_le ..).trans (Nat.add_le_add cb.le c)
    intro q hq
    rcases mem_insert.mp hq with rfl|m
    · refine cb.ge.trans (card_le_card ?_)
      intro d hd
      exact mem_filter.mpr ⟨mem_union_left _ hd,(mem_filter.mp (sb hd)).2⟩
    exact (g q m).trans (card_le_card (filter_subset_filter _ subset_union_right))

private theorem reserve_cost (L : ℕ) : ∑ p ∈ L.primeFactors, p ≤ 2*cost L := by
  rw [cost,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  have two := pr.two_le
  have low : p-1 ≤ L.factorization p * (p-1) :=
    Nat.le_mul_of_pos_left _ (pr.factorization_pos_of_dvd ne dv)
  omega

theorem Stable.protect (h : Stable D) (v : ∀ d ∈ D, 1 < d) :
    ∃ A ⊆ D, A.card ≤ 2*cost (period D) ∧
      ∀ B : Mask, A ⊆ B → B ⊆ D → Stable B := by
  obtain ⟨A,ha,c,g⟩ := reserve h v (Subset.refl _)
  refine ⟨A,ha,c.trans (reserve_cost _),fun B ab bd => ?_⟩
  apply Subset.antisymm _ (Profile.fewer B)
  intro d hd
  refine mem_filter.mpr ⟨hd,fun p hp => ?_⟩
  have ne : d ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have dv := divides_period (bd hd)
  have pl := Nat.primeFactors_mono dv (period_ne v) hp
  have le := (Nat.factorization_le_iff_dvd ne (period_ne v)).mpr dv p
  refine (g p pl).trans (card_le_card ?_)
  intro i hi
  obtain ⟨hi,div⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ab hi,(Nat.pow_dvd_pow p le).trans div⟩

end Erdos1189.Sieved
