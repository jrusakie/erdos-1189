import Erdos1189.Maximum
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Divisors

/-!
# Sun's family of irreducible divisor sets

This separate argument is included for a self-contained treatment of
the fourth question. The result is due to Zhi-Wei Sun (2007).
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos1189

def sunSet (p : ℕ) := (2^(p-1)*p).divisors.filter (1 < ·)
def oddTags (p : ℕ) := (range p).image (fun i => 2^i * p)
def sunResidue (p m : ℕ) : ℤ :=
  if p ∣ m then (2:ℤ)^(p-1) * ((m / p).factorization 2 : ℕ) else ↑(m / 2)

variable {p m : ℕ}

theorem mem_sunSet (h : p.Prime) :
    m ∈ sunSet p ↔ m ∣ 2^(p-1)*p ∧ 1 < m := by
  have hn : (2:ℕ) ^ (p-1) * p ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) h.ne_zero
  rw [sunSet, mem_filter, Nat.mem_divisors, and_iff_left hn]

theorem tag_of_multiple (h : p.Prime) (hm : m ∈ sunSet p) (hd : p ∣ m) :
    m ∈ oddTags p := by
  obtain ⟨d, rfl⟩ := exists_eq_mul_left_of_dvd hd
  have he := Nat.dvd_of_mul_dvd_mul_right h.pos ((mem_sunSet h).mp hm).1
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  have := h.two_le
  exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩

theorem sun_bound (h : p.Prime) : (sunSet p).card ≤ p - 1 + p := by
  have hs : sunSet p ⊆ binaryList (p-1) ∪ oddTags p := by
    intro m hm
    by_cases hd : p ∣ m
    · exact mem_union_right _ (tag_of_multiple h hm hd)
    have hc := (h.coprime_iff_not_dvd.mpr hd).symm
    obtain ⟨hd', ht⟩ := (mem_sunSet h).mp hm
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hc.dvd_of_dvd_mul_right hd')
    have hn : i ≠ 0 := by intro he; simp [he] at ht
    exact mem_union_left _ (mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, hi⟩, rfl⟩)
  have he := (card_le_card hs).trans (card_union_le _ _)
  apply he.trans
  rw [binaryList, oddTags]
  exact Nat.add_le_add (card_image_le.trans (by rw [Nat.card_Icc]; omega))
    (card_image_le.trans (by rw [card_range]))

theorem sun_covers (h : p.Prime) (hp : 3 ≤ p) : IsCoveringSet (sunSet p) := by
  refine ⟨fun _ hm => ((mem_sunSet h).mp hm).2, sunResidue p, ?_⟩
  intro z
  by_cases hz : (2:ℤ)^(p-1) ∣ z
  · obtain ⟨t, rfl⟩ := hz
    let i := (t % (p:ℤ)).toNat
    have hp' : (0:ℤ) < p := by exact_mod_cast h.pos
    have hn := Int.emod_nonneg t hp'.ne'
    have hi : i < p := (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos t hp')
    have hr : t ≡ (i:ℤ) [ZMOD p] := by
      unfold i Int.ModEq
      rw [Int.toNat_of_nonneg hn, Int.emod_emod]
    have hd : 2^i ∣ (2:ℕ)^(p-1) := Nat.pow_dvd_pow _ (by omega)
    refine ⟨2^i * p, (mem_sunSet h).mpr ⟨mul_dvd_mul hd (dvd_refl _),
      h.one_lt.trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))⟩, ?_⟩
    rw [sunResidue, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ h.pos,
      Nat.factorization_pow_self Nat.prime_two]
    push_cast
    have hdi : (2:ℤ)^i ∣ (2:ℤ)^(p-1) := by exact_mod_cast hd
    exact (hr.mul_left' (c := (2:ℤ)^(p-1))).of_dvd (mul_dvd_mul hdi (dvd_refl _))
  · obtain ⟨b, hb, he⟩ := low_bit z _ hz
    have hn : ¬ p ∣ 2^(b+1) := fun hpow => by
      have := Nat.le_of_dvd (by decide : 0 < 2) (h.dvd_of_dvd_pow hpow)
      omega
    refine ⟨2^(b+1), (mem_sunSet h).mpr ⟨dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow _ hb) _, Nat.one_lt_pow (by omega) (by decide)⟩, ?_⟩
    rw [sunResidue, ite_eq_right hn, show 2 ^ (b+1) / 2 = (2:ℕ)^b from by
      rw [pow_succ, Nat.mul_div_cancel _ (by decide)]]
    push_cast
    exact he

theorem sun_forced (h : p.Prime) (hp : 3 ≤ p) {M : Finset ℕ}
    (hm : IsIrreducibleCoveringSet M) (hs : M ⊆ sunSet p) :
    (sunSet p).card ≤ M.card := by
  have hd : period M ∣ 2^(p-1)*p := lcm_dvd fun _ hx => ((mem_sunSet h).mp (hs hx)).1
  obtain ⟨q, hq, h3, he⟩ := three_or_more hm
  have heq : q = p := by
    rcases hq.dvd_mul.mp (he.trans hd) with hpow | hdiv
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow hpow)
      omega
    · exact ((Nat.dvd_prime h).mp hdiv).resolve_left (by omega)
  subst q
  have hmult := prime_multiplicity hm h (by decide : 0 < 1)
    (show p^1 ∣ period M by simpa using he)
  have hsub : M.filter (fun m => p^1 ∣ m) ⊆ oddTags p := by
    intro m hl
    obtain ⟨hx, hy⟩ := mem_filter.mp hl
    exact tag_of_multiple h (hs hx) (by simpa using hy)
  have he : M.filter (fun m => p^1 ∣ m) = oddTags p :=
    eq_of_subset_of_card_le hsub (card_image_le.trans ((card_range p).le.trans hmult))
  have htop : 2^(p-1)*p ∈ M := by
    have ht : 2^(p-1)*p ∈ oddTags p := mem_image.mpr ⟨p-1, mem_range.mpr (by omega), rfl⟩
    rw [← he] at ht
    exact (mem_filter.mp ht).1
  have hN := period_ne hm.1.1
  have h2 : 2^(p-1) ∣ period M := (dvd_mul_right _ _).trans (divides_period htop)
  have hd2 : 2 ∣ period M := (dvd_pow_self _ (by omega : p - 1 ≠ 0)).trans h2
  have hd3 := (dvd_mul_left _ _).trans (divides_period htop)
  have h2p : ({2,p} : Finset ℕ) ⊆ (period M).primeFactors := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hN⟩
    · rw [mem_singleton] at hr
      rw [hr]
      exact Nat.mem_primeFactors.mpr ⟨h, hd3, hN⟩
  have hh : ∑ r ∈ ({2,p} : Finset ℕ), (period M).factorization r * (r-1)
      ≤ cost (period M) := sum_le_sum_of_subset h2p
  rw [sum_insert (by simp; omega), sum_singleton] at hh
  have hx := (Nat.prime_two.pow_dvd_iff_le_factorization hN).mp h2
  have hy := (h.pow_dvd_iff_le_factorization hN).mp (show p^1 ∣ period M by simpa using hd3)
  have hz := Nat.le_mul_of_pos_left (p-1) hy
  have := simpson hm
  exact (sun_bound h).trans (by omega)

theorem erdos_1189.variants.sun (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) := by
  have h3 : 3 ≤ p := by
    obtain ⟨t, ht⟩ := hodd
    have := hp.two_le
    omega
  refine ⟨sun_covers hp h3, ?_⟩
  intro T ht hc
  obtain ⟨U, hu, hm⟩ := reduce_to_irreducible hc
  have hh := (card_le_card hu).trans_lt (card_lt_card ht)
  exact hh.not_ge (sun_forced hp h3 hm (hu.trans ht.1))

theorem erdos_1189.parts.iv :
    {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨p, hx, hp⟩ := Nat.exists_infinite_primes (x+3)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  exact ⟨_, erdos_1189.variants.sun _ hp ho, lt_of_lt_of_le (show x < p by omega)
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))⟩

end Erdos1189
