import Erdos1189.Examples

/-! A structural check on the pointwise rule.
The fall from k=8 to k=9 rules out interpolation by monotonicity in k. -/
namespace Erdos1189.Small
open Finset
variable {A U : Finset ℕ} {k d : ℕ}

theorem certify (hu : IsCoveringSet U) (rule : ∀ A ⊆ U,
    IsIrreducibleCoveringSet A → A.card < U.card → False) :
    IsIrreducibleCoveringSet U := by
  refine ⟨hu,fun T st hc => ?_⟩
  obtain ⟨A,sa,hi⟩ := reduce_to_irreducible hc
  exact rule A (sa.trans st.1) hi ((card_le_card sa).trans_lt (card_lt_card st))

theorem test (h : IsIrreducibleCoveringSet A) (lt : A.card ≤ k) (dv : d ∣ period A) :
    d ≤ 3 * 2^(k-3) :=
  (Nat.le_of_dvd (Nat.pos_of_ne_zero (period_ne h.1.1)) dv).trans
    ((sharp_cutoff h ((by decide : 3 ≤ 5).trans (at_least_five h))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right lt _))))

theorem irr7 : IsIrreducibleCoveringSet seven := by
  apply certify ok7
  intro A s h lt
  rw [show seven.card = 7 by decide] at lt
  by_cases dv : 3^2 ∣ period A
  · have m : 36 ∈ A := forced_power h s Nat.prime_three (by decide : 0 < 2) dv
      (by decide) (by decide)
    exact (by decide : ¬36 ≤ 3 * 2^(6-3)) (test h (k:=6) (by omega) (divides_period m))
  · have sub : A ⊆ seven.filter (fun d => ¬3^2 ∣ d) :=
      fun _ e => mem_filter.mpr ⟨s e,fun f => dv (f.trans (divides_period e))⟩
    exact (by decide : ¬5 ≤ (seven.filter fun d => ¬3^2 ∣ d).card)
      ((at_least_five h).trans (card_le_card sub))

theorem irr8 : IsIrreducibleCoveringSet eight := by
  apply certify ok8
  intro A s h lt
  rw [show eight.card = 8 by decide] at lt
  by_cases dv : 3^2 ∣ period A
  · have m : 36 ∈ A := forced_power h s Nat.prime_three (by decide : 0 < 2) dv
      (by decide) (by decide)
    by_cases v : 2^3 ∣ period A
    · have dd : 72 ∣ period A :=
        (by decide : 72 ∣ Nat.lcm (2^3) 36).trans (Nat.lcm_dvd v (divides_period m))
      exact (by decide : ¬72 ≤ 3 * 2^(7-3)) (test h (k:=7) (by omega) dd)
    · have sub : A ⊆ eight.filter (fun d => ¬2^3 ∣ d) :=
        fun _ e => mem_filter.mpr ⟨s e,fun f => v (f.trans (divides_period e))⟩
      have c : A.card ≤ 6 := (card_le_card sub).trans (by decide)
      exact (by decide : ¬36 ≤ 3 * 2^(6-3)) (test h c (divides_period m))
  · have sub : A ⊆ eight.filter (fun d => ¬3^2 ∣ d) :=
      fun _ e => mem_filter.mpr ⟨s e,fun f => dv (f.trans (divides_period e))⟩
    have eq := eq_of_subset_of_card_le sub ((by decide :
        (eight.filter fun d => ¬3^2 ∣ d).card ≤ 5).trans (at_least_five h))
    have m : 24 ∈ A := by rw [eq]; decide
    have c : A.card ≤ 5 := (card_le_card sub).trans (by decide)
    exact (by decide : ¬24 ≤ 3 * 2^(5-3)) (test h c (divides_period m))

theorem irr9 : IsIrreducibleCoveringSet nine := by
  apply certify ok9
  intro A s h lt
  rw [show nine.card = 9 by decide] at lt
  have b : ∀ d ∈ A, d ≤ 35 := fun d e => (by decide : ∀ d ∈ nine, d ≤ 35) d (s e)
  rcases five_jump h b with ha|⟨_,hc⟩
  · have sub : A ⊆ nine ∩ small := fun _ e => mem_inter.mpr ⟨s e,ha e⟩
    exact (by decide : ¬5 ≤ (nine ∩ small).card) ((at_least_five h).trans (card_le_card sub))
  · exact lt.not_ge hc

theorem values :
    Grid.minimum 5 = some 12 ∧ Grid.minimum 6 = some 24 ∧ Grid.minimum 7 = some 36 ∧
    Grid.minimum 8 = some 36 ∧ Grid.minimum 9 = some 30 := by
  refine ⟨restore (by decide) (sharp_maximum 5 (by decide)).1 (by decide),
    restore (by decide) (sharp_maximum 6 (by decide)).1 (by decide),
    restore (by decide) ⟨seven,irr7,by decide,by decide,?_⟩ (by decide),
    restore (by decide) ⟨eight,irr8,by decide,by decide,?_⟩ (by decide),
    restore (by decide) ⟨nine,irr9,by decide,by decide,?_⟩ (by decide)⟩
  · exact fun d hd => (by decide : ∀ d ∈ seven, d ≤ 36) d hd
  · exact fun d hd => (by decide : ∀ d ∈ eight, d ≤ 36) d hd
  · exact fun d hd => (by decide : ∀ d ∈ nine, d ≤ 30) d hd

end Erdos1189.Small
