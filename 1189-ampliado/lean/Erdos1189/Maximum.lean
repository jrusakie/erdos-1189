import Erdos1189.Top
import Erdos1189.Counts

/-!
# Attainment of the sharp cutoff

The witnesses use powers of two and exactly three multiples of three.
The latter are forced by prime multiplicity in any irreducible subcover,
including after arbitrary reassignment of residues.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos1189

variable {M : Finset ℕ} {a : ℕ}

theorem three_or_more (h : IsIrreducibleCoveringSet M) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ p ∣ period M := by
  obtain ⟨j, hj⟩ := large_alphabet h
  simp only [Alphabet, Fintype.card_fin] at hj
  exact ⟨_, base_prime j, hj, (Nat.mem_primeFactors.mp j.fst.property).2.1⟩

theorem at_least_five (h : IsIrreducibleCoveringSet M) : 5 ≤ M.card := by
  obtain ⟨p, hp, h3, hd⟩ := three_or_more h
  have hd' : p ^ 1 ∣ period M := by rwa [pow_one]
  have hk := (prime_multiplicity h hp (by decide : 0 < 1) hd').trans
    (card_filter_le _ _)
  have he := sharp_cutoff h (h3.trans hk)
  have hh : ∀ m ∈ M, m ≤ period M := fun _ hm =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero (period_ne h.1.1)) (divides_period hm)
  have hl := power_bound h hp (by decide : 0 < 1) hd' hh
  by_contra! hsmall
  have hu : period M ≤ 3 * 2 ^ 1 :=
    he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb : 3 ^ 2 ≤ period M := (Nat.pow_le_pow_left h3 2).trans hl
  omega

theorem reduce_to_irreducible (h : IsCoveringSet M) :
    ∃ U, U ⊆ M ∧ IsIrreducibleCoveringSet U := by
  let T := M.powerset.filter IsCoveringSet
  have hn : T.Nonempty := ⟨M, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩⟩
  obtain ⟨U, hu, hmin⟩ := exists_min_image T card hn
  obtain ⟨hs, hc⟩ := mem_filter.mp hu
  refine ⟨U, mem_powerset.mp hs, hc, ?_⟩
  intro V hv hV
  exact (card_lt_card hv).not_ge (hmin V (mem_filter.mpr
    ⟨mem_powerset.mpr (hv.1.trans (mem_powerset.mp hs)), hV⟩))

def binaryList (a : ℕ) := (Icc 1 a).image (fun i => 2^i)

def extremal (a : ℕ) := insert (3 * 2^a) (insert 6 (insert 3 (binaryList a)))

def extremalResidue (a m : ℕ) : ℤ :=
  if m = 3 then 1 else if m = 6 then 2 else if m = 2^a then 0 else ↑(m/2)

theorem no_three {m : ℕ} (hm : m ∈ binaryList a) : ¬ 3 ∣ m := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hm
  exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

theorem extremal_size (ha : 2 ≤ a) : (extremal a).card = a + 3 := by
  have h3 : 3 ∉ binaryList a := fun h => no_three h (dvd_refl _)
  have h6 : 6 ∉ binaryList a := fun h => no_three h (by decide)
  have ht : 3 * 2^a ∉ binaryList a := fun h => no_three h (dvd_mul_right _ _)
  have hl : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hx : 3 * 2^a ≠ 6 := by omega
  have hy : 3 * 2^a ≠ 3 := by omega
  rw [extremal, card_insert_of_notMem (by simp [ht, hx, hy]),
    card_insert_of_notMem (by simp [h6]), card_insert_of_notMem h3,
    binaryList, card_image_of_injective _ (Nat.pow_right_injective (by decide)),
    Nat.card_Icc]
  omega

theorem extremal_odd (hm : IsIrreducibleCoveringSet M)
    (hs : M ⊆ extremal a) : 3 * 2^a ∈ M := by
  obtain ⟨p, hp, h3, hd⟩ := three_or_more hm
  have hd' : p^1 ∣ period M := by rwa [pow_one]
  have hle := prime_multiplicity hm hp (by decide : 0 < 1) hd'
  by_contra ht
  have hb : M.filter (fun m => p^1 ∣ m) ⊆ ({6, 3} : Finset ℕ) := by
    intro m h
    obtain ⟨hm, hx⟩ := mem_filter.mp h
    rw [pow_one] at hx
    have hg := hs hm
    simp only [extremal, mem_insert] at hg
    rcases hg with rfl | rfl | rfl | hbin
    · exact (ht hm).elim
    · simp
    · simp
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hbin
      have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hx)
      omega
  have := hle.trans (card_le_card hb)
  rw [show ({6, 3} : Finset ℕ).card = 2 by decide] at this
  omega

theorem forced_size (ha : 2 ≤ a) (hm : IsIrreducibleCoveringSet M)
    (hs : M ⊆ extremal a) : a + 3 ≤ M.card := by
  have hd := divides_period (extremal_odd hm hs)
  have hn := period_ne hm.1.1
  have h2 : 2^a ∣ period M := (dvd_mul_left _ _).trans hd
  have h3 : 3^1 ∣ period M := by rw [pow_one]; exact (dvd_mul_right _ _).trans hd
  have h23 : ({2,3} : Finset ℕ) ⊆ (period M).primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        (dvd_pow_self _ (by omega : a ≠ 0)).trans h2, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by simpa using h3, hn⟩
  have hh : ∑ p ∈ ({2,3} : Finset ℕ), (period M).factorization p * (p-1)
      ≤ cost (period M) := sum_le_sum_of_subset h23
  rw [sum_insert (by decide), sum_singleton] at hh
  have he := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h2
  have hf := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp h3
  have := simpson hm
  omega

theorem low_bit (z : ℤ) (a : ℕ) (hz : ¬ (2:ℤ)^a ∣ z) :
    ∃ b < a, z ≡ 2^b [ZMOD (2:ℤ)^(b+1)] := by
  induction a with
  | zero => simp at hz
  | succ a ih =>
    by_cases h : (2:ℤ)^a ∣ z
    · obtain ⟨q, rfl⟩ := h
      have hq : ¬ (2:ℤ) ∣ q := by
        intro hq
        rw [pow_succ] at hz
        exact hz (mul_dvd_mul (dvd_refl _) hq)
      have hr : q ≡ 1 [ZMOD 2] := Int.modEq_iff_dvd.mpr (by omega)
      refine ⟨a, Nat.lt_succ_self _, ?_⟩
      rw [pow_succ]
      simpa only [mul_one] using (hr.mul_left' (c := (2:ℤ)^a))
    · obtain ⟨b, hb, he⟩ := ih h
      exact ⟨b, hb.trans (Nat.lt_succ_self _), he⟩

theorem extremal_covers (ha : 2 ≤ a) : IsCoveringSet (extremal a) := by
  have hl : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have has (b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) : 2^b ∈ binaryList a :=
    mem_image.mpr ⟨b, mem_Icc.mpr ⟨hb, hba⟩, rfl⟩
  have h3 (m : ℕ) (hm : m ∈ binaryList a) : m ≠ 3 ∧ m ≠ 6 :=
    ⟨fun he => no_three hm (he ▸ dvd_refl _), fun he => no_three hm (by rw [he]; decide)⟩
  refine ⟨?_, extremalResidue a, ?_⟩
  · intro m hm
    simp only [extremal, mem_insert] at hm
    rcases hm with rfl | rfl | rfl | hbin
    · omega
    · decide
    · decide
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hbin
      exact Nat.one_lt_pow (Nat.ne_of_gt (mem_Icc.mp hb).1) (by decide)
  · intro z
    by_cases hz : (2:ℤ)^a ∣ z
    · have hbin := has a (by omega) le_rfl
      refine ⟨2^a, by simp [extremal, hbin], ?_⟩
      simp only [extremalResidue, (h3 _ hbin).1, (h3 _ hbin).2, ite_false, ite_true,
        Nat.cast_pow, Nat.cast_ofNat, Int.modEq_zero_iff_dvd]
      exact hz
    obtain ⟨b, hb, he⟩ := low_bit z a hz
    by_cases hba : b + 1 = a
    · have hpos : 0 < b := by omega
      have hz2 : (2:ℤ) ∣ z := by
        have hmod := he.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero b))
        exact hmod.dvd_iff.mpr (dvd_pow_self _ hpos.ne')
      by_cases h1 : z ≡ 1 [ZMOD 3]
      · refine ⟨3, by simp [extremal], ?_⟩
        simpa [extremalResidue] using h1
      by_cases h2 : z ≡ 2 [ZMOD 6]
      · refine ⟨6, by simp [extremal], ?_⟩
        simpa [extremalResidue] using h2
      have hz3 : (3:ℤ) ∣ z := by
        have hne : ¬ z ≡ 2 [ZMOD 3] := by
          intro h
          have hzero : z ≡ 2 [ZMOD 2] := (Int.modEq_zero_iff_dvd.mpr hz2).trans
            (Int.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
          exact h2 ((Int.modEq_and_modEq_iff_modEq_mul (by decide :
            (2:ℤ).natAbs.Coprime (3:ℤ).natAbs)).mp ⟨hzero, h⟩)
        rw [← Int.modEq_zero_iff_dvd]
        unfold Int.ModEq at h1 hne ⊢
        omega
      have ht3 : z ≡ 3 * 2^b [ZMOD 3] :=
        (Int.modEq_zero_iff_dvd.mpr hz3).trans
          (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
      have ht2 : z ≡ 3 * 2^b [ZMOD (2:ℤ)^(b+1)] := by
        apply he.trans
        rw [Int.modEq_iff_dvd, pow_succ]
        exact ⟨1, by rw [mul_one]; omega⟩
      have hcop : (3:ℤ).natAbs.Coprime ((2:ℤ)^(b+1)).natAbs := by
        rw [Int.natAbs_pow]
        exact Nat.Coprime.pow_right _ (by decide)
      have hg := (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ht3, ht2⟩
      refine ⟨3 * 2^a, by simp [extremal], ?_⟩
      rw [extremalResidue, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ← hba, show 3 * 2 ^ (b+1) / 2 = 3 * 2 ^ b from by
          rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]]
      push_cast
      exact hg
    · have hm := has (b + 1) (by omega) hb
      have hne : 2^(b+1) ≠ (2:ℕ)^a := (Nat.pow_right_injective (by decide)).ne hba
      refine ⟨2^(b+1), by simp [extremal, hm], ?_⟩
      rw [extremalResidue, ite_eq_right (h3 _ hm).1, ite_eq_right (h3 _ hm).2, ite_eq_right hne,
        show 2 ^ (b+1) / 2 = (2:ℕ) ^ b from by
          rw [pow_succ, Nat.mul_div_cancel _ (by decide)]]
      push_cast
      exact he

theorem extremal_irreducible (ha : 2 ≤ a) :
    IsIrreducibleCoveringSet (extremal a) := by
  refine ⟨extremal_covers ha, ?_⟩
  intro T ht hc
  obtain ⟨U, hu, hm⟩ := reduce_to_irreducible hc
  have hh := (card_le_card hu).trans_lt (card_lt_card ht)
  rw [extremal_size ha] at hh
  exact hh.not_ge (forced_size ha hm (hu.trans ht.1))

theorem admissible_size (k : ℕ) :
    (∃ M, IsIrreducibleCoveringSet M ∧ M.card = k) ↔ 5 ≤ k := by
  constructor
  · rintro ⟨M, hm, rfl⟩
    exact at_least_five hm
  · intro hk
    have ha : 2 ≤ k - 3 := by omega
    exact ⟨_, extremal_irreducible ha, (extremal_size ha).trans (by omega)⟩

theorem sharp_maximum (k : ℕ) (hk : 5 ≤ k) :
    IsGreatest (largestModulus k) (3 * 2^(k-3)) := by
  have hb (M : Finset ℕ) (hm : IsIrreducibleCoveringSet M) (hc : M.card = k)
      (m : ℕ) (he : m ∈ M) : m ≤ 3 * 2^(k-3) := by
    rw [← hc]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (period_ne hm.1.1))
      (divides_period he)).trans (sharp_cutoff hm (by omega))
  have ha : 2 ≤ k - 3 := by omega
  have hc : (extremal (k-3)).card = k := (extremal_size ha).trans (by omega)
  refine ⟨⟨_, extremal_irreducible ha, hc, ?_, ?_⟩, ?_⟩
  · exact mem_insert_self _ _
  · exact fun m hm => hb _ (extremal_irreducible ha) hc m hm
  · rintro m ⟨M, hm, he, hx⟩
    exact hb M hm he m hx.1

end Erdos1189
