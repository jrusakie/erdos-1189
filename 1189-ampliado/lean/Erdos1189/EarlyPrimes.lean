import Erdos1189.AnchorStep
import Mathlib.NumberTheory.Bertrand
/-! Enough distinct preceding divisors, even before the asymptotic
reservoir of choices is large. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
open Count1189 (Path Many fresh_count finiteCounts)
variable {p t s k n j i : ℕ} {a b d : ℝ}
variable {P : ℕ} {x y : ℝ} {M : Finset ℕ}

def earlier (p : ℕ) := (range p).filter Nat.Prime

theorem sufficient (h : p.Prime) : p-1 ≤ 2^(earlier p).card := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases h.eq_two_or_odd with rfl|u
    · exact one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
    have t := h.two_le
    obtain ⟨q,g,z,b⟩ := Nat.exists_prime_lt_and_le_two_mul (p/2) (by omega)
    have l : q < p := by omega
    have d : 2^(earlier q).card * 2 ≤ 2^(earlier p).card := by
      rw [←pow_succ]
      have m : earlier q ⊂ earlier p := by
        refine ⟨filter_subset_filter _ (range_mono l.le),?_⟩
        intro s
        exact notMem_range_self (mem_filter.mp (s (mem_filter.mpr ⟨mem_range.mpr l,g⟩))).1
      exact Nat.pow_le_pow_right (by decide) (card_lt_card m)
    have a := ih q l g
    omega

theorem supply_old (v : P ≠ 0) (h : p.Prime) (s : earlier p ⊆ P.primeFactors) :
    p-1 ≤ (newRows P p).card := by
  let T := (P*p).primeFactors
  have g := mul_ne_zero v h.ne_zero
  have m : p ∈ T := Nat.mem_primeFactors.mpr ⟨h,dvd_mul_left _ _,g⟩
  let f (q : ℕ) := P.factorization q + 1
  have b : P.divisors.card = ∏ q ∈ T, f q := by
    rw [Nat.card_divisors v]
    refine prod_subset ?_ ?_
    · unfold T
      rw [Nat.primeFactors_mul v h.ne_zero]
      exact subset_union_left
    · intro q _ r
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at r
      simp [r]
  rw [←mul_prod_erase T f m] at b
  have a : (newRows P p).card = ∏ q ∈ T.erase p, f q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < f p by unfold f; omega)
    exact (fresh_count v h).1.symm.trans b
  have sub : earlier p ⊆ T.erase p := by
    intro q r
    refine mem_erase.mpr ⟨(mem_range.mp (mem_filter.mp r).1).ne,?_⟩
    unfold T
    rw [Nat.primeFactors_mul v h.ne_zero]
    exact mem_union_left _ (s r)
  rw [a]
  refine (sufficient h).trans (le_trans (b:=∏ q ∈ earlier p, f q) ?_
    (prod_le_prod_of_subset_of_one_le₀ sub (by simp) (by simp [f])))
  rw [←prod_const]
  apply prod_le_prod
  intro q r
  have y := s r
  rw [←Nat.support_factorization,Finsupp.mem_support_iff] at y
  unfold f
  omega

end
end Erdos1189.Refined
