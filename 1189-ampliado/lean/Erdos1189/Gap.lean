import Erdos1189.Below
import Erdos1189.Optimal

namespace Erdos1189.Small
open Finset
variable {A : Finset ℕ} {k x n : ℕ}

theorem first_critical : IsIrreducibleCoveringSet twelve := by
  rw [show twelve = extremal 2 by decide]
  exact extremal_irreducible (by decide)

theorem few (h : IsIrreducibleCoveringSet A) (ha : A ⊆ small) : A.card ≤ 6 := by
  by_contra! hbig
  have eq := eq_of_subset_of_card_le ha (show small.card ≤ A.card from
    (by decide : small.card ≤ 7).trans hbig)
  rw [eq] at h
  exact h.2 twelve (by decide) first_critical.1

theorem gaps (h : IsIrreducibleCoveringSet A) (b : ∀ d ∈ A, d ≤ 35) :
    (A = twelve) ∨ (24 ∈ A ∧ A.card ≤ 6) ∨ (30 ∈ A ∧ 9 ≤ A.card) := by
  rcases five_jump h b with ha|s
  · by_cases mem : 24 ∈ A
    · exact Or.inr (Or.inl ⟨mem,few h ha⟩)
    have no : ¬2^3 ∣ period A := fun dv =>
      mem (forced_power h ha Nat.prime_two (by decide : 0 < 3) dv (by decide) (by decide))
    have sub : A ⊆ twelve := by
      have test : small.filter (fun d => ¬2^3 ∣ d) ⊆ twelve := by decide
      exact fun _ hd => test (mem_filter.mpr ⟨ha hd,fun e => no (e.trans (divides_period hd))⟩)
    exact Or.inl (eq_of_subset_of_card_le sub ((by decide : twelve.card ≤ 5).trans
      (at_least_five h)))
  · exact Or.inr (Or.inr s)

theorem peak_lower (hx : x ∈ largestModulus k) :
    12 ≤ x ∧ (6 ≤ k → 24 ≤ x) ∧ (7 ≤ k → 30 ≤ x) ∧ (7 ≤ k → k ≤ 8 → 36 ≤ x) := by
  obtain ⟨A,h,rfl,hx⟩ := hx
  by_cases b : x ≤ 35
  · rcases gaps h (fun _ hd => (hx.2 hd).trans b) with rfl|⟨m,l⟩|⟨m,l⟩
    · have h12 := hx.2 (show 12 ∈ twelve by decide)
      have := show twelve.card = 5 by decide
      omega
    · have := hx.2 m
      omega
    · have := hx.2 m
      omega
  · omega

theorem restore (hi : k ∈ ({5,6,7,8,9} : Finset ℕ)) (hx : x ∈ largestModulus k)
    (val : x = if k = 5 then 12 else if k = 6 then 24 else if k = 9 then 30 else 36) :
    Grid.minimum k = some x := by
  simp only [mem_insert, mem_singleton] at hi
  obtain ⟨n,hn,lb⟩ := Grid.minimum_exact (show 5 ≤ k by omega)
  have he := peak_lower lb.1
  have le := lb.2 hx
  have eq : n = x := by split_ifs at val <;> omega
  rwa [←eq]

end Erdos1189.Small
