import Erdos1189.Simpson

/-!
# Multiplicities and the sharp upper cutoff

For each prime power in the period at least p distinct moduli contain
it. This gives a support bound for the minimum search. An alphabet
with at least three letters improves the period estimate by 3/4.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos1189

variable {M : Finset ℕ} {p a x : ℕ}

theorem prime_multiplicity (h : IsIrreducibleCoveringSet M) (hp : p.Prime)
    (ha : 0 < a) (hd : p ^ a ∣ period M) :
    p ≤ (M.filter (fun m => p ^ a ∣ m)).card := by
  have hn := period_ne h.1.1
  have he := (hp.pow_dvd_iff_le_factorization hn).mp hd
  have hm : p ∈ (period M).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (Nat.ne_of_gt ha)).trans hd, hn⟩
  let j : Place (period M) := ⟨⟨p, hm⟩, ⟨a - 1, by change a - 1 < (period M).factorization p; omega⟩⟩
  let f : Fin (p - 1) → Slot (Alphabet (L := period M)) := fun i =>
    ⟨j, ⟨i.val, by simp only [Alphabet, Fintype.card_fin]; exact i.isLt⟩⟩
  let U := univ.image f
  have hc : U.card = p - 1 := by
    have hf : Function.Injective f := by
      intro i k h
      exact Fin.ext (congrArg (fun z : Slot (Alphabet (L := period M)) => z.snd.val) h)
    rw [show U = univ.image f from rfl, card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  have hpos : U.Nonempty := card_pos.mp (by rw [hc]; have := hp.two_le; omega)
  obtain ⟨r, hr⟩ := minimal_boxes h
  have hs := strict_expansion (supports M) r hr U hpos
    (fun q _ => active h.1.1 q.fst)
  have hle : (neighbours (touches (supports M)) U).card ≤
      (M.filter (fun m => p ^ a ∣ m)).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)
    intro i hi
    obtain ⟨q, hq, ht⟩ := mem_neighbours.mp hi
    obtain ⟨b, _, rfl⟩ := mem_image.mp hq
    have hlt : a - 1 < i.val.factorization p := mem_support.mp ht
    have hi0 := ne_of_gt (Nat.zero_lt_one.trans (h.1.1 _ i.property))
    exact mem_filter.mpr ⟨i.property, (hp.pow_dvd_iff_le_factorization hi0).mpr (by omega)⟩
  rw [hc] at hs
  omega

theorem power_bound (h : IsIrreducibleCoveringSet M) (hp : p.Prime)
    (ha : 0 < a) (hd : p ^ a ∣ period M) (hx : ∀ m ∈ M, m ≤ x) :
    p ^ (a+1) ≤ x := by
  have htop : (M.filter (fun m => p ^ a ∣ m)).card ≤ (Ioc 0 (x / p^a)).card := by
    refine card_le_card_of_injOn (fun m => m / p ^ a) ?_ ?_
    · intro m hm
      obtain ⟨hm, he⟩ := mem_filter.mp hm
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_one.trans (h.1.1 m hm)) he)
        (pow_pos hp.pos _), Nat.div_le_div_right (hx m hm)⟩
    · intro m hm n hn he
      have hh := congrArg (· * p ^ a) he
      simpa only [Nat.div_mul_cancel (mem_filter.mp hm).2,
        Nat.div_mul_cancel (mem_filter.mp hn).2] using hh
  rw [Nat.card_Ioc, Nat.sub_zero] at htop
  rw [pow_succ', ← Nat.le_div_iff_mul_le (pow_pos hp.pos _)]
  exact (prime_multiplicity h hp ha hd).trans htop

theorem large_alphabet (h : IsIrreducibleCoveringSet M) :
    ∃ j : Place (period M), 3 ≤ Fintype.card (Alphabet j) := by
  let L := period M
  by_contra! hsmall
  have he : ∀ j : Place L, Fintype.card (Alphabet j) = 2 := by
    intro j
    have hx : 2 ≤ Fintype.card (Alphabet j) := by
      simp only [Alphabet, Fintype.card_fin]
      exact (base_prime j).two_le
    exact le_antisymm (Nat.le_of_lt_succ (hsmall j)) hx
  have hl : L = 2 ^ Fintype.card (Place L) := by
    calc
      L = Fintype.card (Digits L) := (card_digits (period_ne h.1.1)).symm
      _ = 2 ^ Fintype.card (Place L) := by
        unfold Digits Word
        rw [Fintype.card_pi]
        simp only [he, prod_const, card_univ]
  have hL : 0 < L := Nat.pos_of_ne_zero (period_ne h.1.1)
  have hm : ∀ m ∈ M, m ≤ L := fun _ h => Nat.le_of_dvd hL (divides_period h)
  have hpos : 0 < Fintype.card (Place L) := by
    obtain ⟨m, hi⟩ := h.1.nonempty
    by_contra! hz
    have hx := hm m hi
    have hy := h.1.1 m hi
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hl
    omega
  have hq := power_bound h Nat.prime_two hpos (dvd_of_eq hl.symm) hm
  rw [pow_succ, ← hl] at hq
  omega

theorem letter_gain (n : ℕ) (hn : 3 ≤ n) : 4 * n ≤ 3 * 2 ^ (n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ]
    omega

theorem period_gain (h : IsIrreducibleCoveringSet M) :
    4 * period M ≤ 3 * 2 ^ cost (period M) := by
  obtain ⟨j, hj⟩ := large_alphabet h
  let A (i : Place (period M)) := Fintype.card (Alphabet i)
  have he : period M = ∏ i, A i := by
    conv_lhs => rw [← card_digits (period_ne h.1.1)]
    unfold Digits Word
    rw [Fintype.card_pi]
  have hu (i : Place (period M)) : A i ≤ 2 ^ (A i - 1) := by
    have hpos : 0 < A i := Fintype.card_pos
    have := Nat.lt_two_pow_self (n := A i - 1)
    omega
  conv_lhs => rw [he]
  rw [cost_eq_slots, ← prod_pow_eq_pow_sum]
  change 4 * (∏ i, A i) ≤ 3 * ∏ i, 2 ^ (A i - 1)
  rw [← mul_prod_erase univ A (mem_univ j),
    ← mul_prod_erase univ (fun i => 2 ^ (A i - 1)) (mem_univ j), ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul (letter_gain _ hj) (prod_le_prod fun i _ => hu i)

theorem sharp_cutoff (h : IsIrreducibleCoveringSet M) (hk : 3 ≤ M.card) :
    period M ≤ 3 * 2 ^ (M.card - 3) := by
  have hs := simpson h
  have hle : 4 * period M ≤ 3 * 2 ^ (M.card - 3 + 2) :=
    (period_gain h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [pow_add] at hle
  omega

end Erdos1189
