/-
SPDX-License-Identifier: Apache-2.0
Adapted 24 December 2026 for Lean 4.34.1, with narrower imports, file
boundaries and changes to proofs. The last theorem is refactored below
to give a finite catalogue and a bound on the size of its code. Source lines 4824--5634 of
Raditya Muhyidin Wijaya, Counting irreducible covering sets by prime extensions,
v1.0, 20 December 2026, https://doi.org/10.5281/zenodo.25438616.
The upper bound is credited in that deposit to @gdyan2022, the PNT component
to PrimeNumberTheoremAnd and @ldy985. The lower bound credits Star Fleet Math
and Wouter van Doorn for the frame. See the accompanying notices.
-/
import Erdos1189.WRounds
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Section 4: Explicit Finite Code Injection and Cardinality Bound for `irreducibleCount k`. -/

namespace Erdos1189BBMST

open Finset Real Filter
open scoped Classical

section CountingInjection

/-- The big prime-power coordinates `v = (p, j)` of `N` with `M_cut ≤ p`. -/
def bigCoords (N M_cut : ℕ) : Finset (CoordIdx N) :=
  Finset.univ.filter fun v : CoordIdx N => M_cut ≤ v.1.1

/-- Simpson's bound implies `|bigCoords N M_cut| ≤ k / (M_cut - 1)`. -/
lemma bigCoords_card_le {N M_cut k : ℕ} (hM2 : 2 ≤ M_cut)
    (hsimp : 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k) :
    (bigCoords N M_cut).card ≤ k / (M_cut - 1) := by
  have hMpos : 0 < M_cut - 1 := by omega
  rw [Nat.le_div_iff_mul_le hMpos]
  calc (bigCoords N M_cut).card * (M_cut - 1)
      = ∑ _v ∈ bigCoords N M_cut, (M_cut - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ bigCoords N M_cut, (v.1.1 - 1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hge : M_cut ≤ v.1.1 := (Finset.mem_filter.mp hv).2
        omega
    _ ≤ ∑ v : CoordIdx N, (v.1.1 - 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ v ∈ primeCoords N, (v.1 - 1) :=
        Finset.sum_coe_sort (primeCoords N) (fun v => v.1 - 1)
    _ = ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) := sum_primeCoords_sub_one N
    _ ≤ k := by omega

/-- Divisors of `N` supported only on primes `< M_cut`. -/
def smallDivs (N M_cut : ℕ) : Finset ℕ :=
  N.divisors.filter fun d => ∀ p ∈ d.primeFactors, p < M_cut

/-- Exact product formula for the number of small-prime divisors of `N`. -/
def dSmall (N M_cut : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (· < M_cut), (N.factorization p + 1)

lemma card_smallDivs_le {N M_cut : ℕ} (hN : 0 < N) :
    (smallDivs N M_cut).card ≤ dSmall N M_cut := by
  let P := N.primeFactors.filter (· < M_cut)
  let f : {d : ℕ // d ∈ smallDivs N M_cut} → (p : {p : ℕ // p ∈ P}) → Fin (N.factorization p.1 + 1) :=
    fun d p =>
      have hdvd : d.1 ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp d.2).1).1
      have hd0 : d.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hdvd
      ⟨d.1.factorization p.1, Nat.lt_succ_of_le
        ((Nat.factorization_le_iff_dvd hd0 hN.ne').mpr hdvd p.1)⟩
  have hfinj : Function.Injective f := by
    intro d1 d2 heq
    apply Subtype.ext
    have hd1 : d1.1 ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp d1.2).1).1
    have hd2 : d2.1 ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp d2.2).1).1
    have hd10 : d1.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hd1
    have hd20 : d2.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hd2
    have hsm1 := (Finset.mem_filter.mp d1.2).2
    have hsm2 := (Finset.mem_filter.mp d2.2).2
    refine Nat.eq_of_factorization_eq hd10 hd20 fun p => ?_
    by_cases hp : p ∈ P
    · have := congrArg (fun g => (g ⟨p, hp⟩).val) heq
      exact this
    · have h1 : p ∉ d1.1.primeFactors := by
        intro hmem
        exact hp (Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hd1 hN.ne' hmem, hsm1 p hmem⟩)
      have h2 : p ∉ d2.1.primeFactors := by
        intro hmem
        exact hp (Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hd2 hN.ne' hmem, hsm2 p hmem⟩)
      rw [factorization_eq_zero_of_notMem_primeFactors h1,
          factorization_eq_zero_of_notMem_primeFactors h2]
  calc (smallDivs N M_cut).card
      = Fintype.card {d : ℕ // d ∈ smallDivs N M_cut} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ((p : {p : ℕ // p ∈ P}) → Fin (N.factorization p.1 + 1)) :=
        Fintype.card_le_of_injective f hfinj
    _ = ∏ p : {p : ℕ // p ∈ P}, (N.factorization p.1 + 1) := by
        simp [Fintype.card_pi]
    _ = dSmall N M_cut := Finset.prod_coe_sort P (fun p => N.factorization p + 1)

/-- Big prime-power coordinates fixed by a modulus `m`. -/
def divBigCoords (N M_cut m : ℕ) : Finset (CoordIdx N) :=
  (bigCoords N M_cut).filter fun v => v.1.2 < m.factorization v.1.1

lemma arithHPlane_fixed_inter_bigCoords (N M_cut m : ℕ) (a : ℤ) :
    (arithHPlane N m a).fixed ∩ bigCoords N M_cut = divBigCoords N M_cut m := by
  ext v
  simp only [Finset.mem_inter, mem_fixed_iff, divBigCoords, Finset.mem_filter, arithHPlane]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    by_cases hlt : v.1.2 < m.factorization v.1.1
    · exact hlt
    · simp [hlt] at h1
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [h2], h1⟩

/-- Number of coordinates in `W` belonging to prime `p`. -/
def coordMult (N : ℕ) (W : Finset (CoordIdx N)) (p : ℕ) : ℕ :=
  (W.filter fun v : CoordIdx N => v.1.1 = p).card

/-- Divisors of `N` supported only on primes `≥ M_cut` whose big coordinates lie inside `W`. -/
def bigDivsIn (N M_cut : ℕ) (W : Finset (CoordIdx N)) : Finset ℕ :=
  N.divisors.filter fun d =>
    (∀ p ∈ d.primeFactors, M_cut ≤ p) ∧ divBigCoords N M_cut d ⊆ W

/-- Upper bound `∏_{p | N, p ≥ M_cut} (coordMult N W p + 1)` on `|bigDivsIn N M_cut W|`. -/
def dBig (N M_cut : ℕ) (W : Finset (CoordIdx N)) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (M_cut ≤ ·), (coordMult N W p + 1)

lemma card_bigDivsIn_le {N M_cut : ℕ} (hN : 0 < N) (W : Finset (CoordIdx N)) :
    (bigDivsIn N M_cut W).card ≤ dBig N M_cut W := by
  let P := N.primeFactors.filter (M_cut ≤ ·)
  have hfac_le_mult : ∀ d ∈ bigDivsIn N M_cut W, ∀ p ∈ P, d.factorization p ≤ coordMult N W p := by
    intro d hd p hp
    rcases Finset.mem_filter.mp hd with ⟨hdN, _, hsub⟩
    rcases Finset.mem_filter.mp hp with ⟨hpN, hpM⟩
    have hdvd : d ∣ N := (Nat.mem_divisors.mp hdN).1
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hdvd
    have hleN : d.factorization p ≤ N.factorization p :=
      (Nat.factorization_le_iff_dvd hd0 hN.ne').mpr hdvd p
    let g : Fin (d.factorization p) → CoordIdx N := fun j =>
      ⟨(p, j.val), mem_primeCoords.mpr ⟨hpN, lt_of_lt_of_le j.isLt hleN⟩⟩
    have hginj : Function.Injective g := by
      intro j1 j2 h
      apply Fin.ext
      exact (Prod.mk.inj (congrArg Subtype.val h)).2
    have hgsub : Finset.univ.image g ⊆ W.filter fun v : CoordIdx N => v.1.1 = p := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_filter.mpr ⟨hsub ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpM⟩, j.isLt⟩
    calc d.factorization p
        = (Finset.univ : Finset (Fin (d.factorization p))).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ coordMult N W p := Finset.card_le_card hgsub
  let f : {d : ℕ // d ∈ bigDivsIn N M_cut W} → (p : {p : ℕ // p ∈ P}) → Fin (coordMult N W p.1 + 1) :=
    fun d p => ⟨d.1.factorization p.1, Nat.lt_succ_of_le (hfac_le_mult d.1 d.2 p.1 p.2)⟩
  have hfinj : Function.Injective f := by
    intro d1 d2 heq
    apply Subtype.ext
    have hd1 : d1.1 ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp d1.2).1).1
    have hd2 : d2.1 ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp d2.2).1).1
    have hd10 : d1.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hd1
    have hd20 : d2.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hd2
    have hbg1 := (Finset.mem_filter.mp d1.2).2.1
    have hbg2 := (Finset.mem_filter.mp d2.2).2.1
    refine Nat.eq_of_factorization_eq hd10 hd20 fun p => ?_
    by_cases hp : p ∈ P
    · exact congrArg (fun g => (g ⟨p, hp⟩).val) heq
    · have h1 : p ∉ d1.1.primeFactors := by
        intro hmem
        exact hp (Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hd1 hN.ne' hmem, hbg1 p hmem⟩)
      have h2 : p ∉ d2.1.primeFactors := by
        intro hmem
        exact hp (Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hd2 hN.ne' hmem, hbg2 p hmem⟩)
      rw [factorization_eq_zero_of_notMem_primeFactors h1,
          factorization_eq_zero_of_notMem_primeFactors h2]
  calc (bigDivsIn N M_cut W).card
      = Fintype.card {d : ℕ // d ∈ bigDivsIn N M_cut W} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ((p : {p : ℕ // p ∈ P}) → Fin (coordMult N W p.1 + 1)) :=
        Fintype.card_le_of_injective f hfinj
    _ = ∏ p : {p : ℕ // p ∈ P}, (coordMult N W p.1 + 1) := by simp [Fintype.card_pi]
    _ = dBig N M_cut W := Finset.prod_coe_sort P (fun p => coordMult N W p + 1)

/-- Adding one coordinate to `W` at most doubles `dBig N M_cut W`. -/
lemma dBig_insert_le (N M_cut : ℕ) (W : Finset (CoordIdx N)) (v0 : CoordIdx N) :
    dBig N M_cut (insert v0 W) ≤ 2 * dBig N M_cut W := by
  unfold dBig
  let P := N.primeFactors.filter (M_cut ≤ ·)
  have hne_eq : ∀ p, p ≠ v0.1.1 → coordMult N (insert v0 W) p = coordMult N W p := by
    intro p hp
    unfold coordMult
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hv, hvp⟩
      · exact absurd hvp.symm hp
      · exact ⟨hv, hvp⟩
    · rintro ⟨hv, hvp⟩
      exact ⟨Or.inr hv, hvp⟩
  have hle_at : coordMult N (insert v0 W) v0.1.1 + 1 ≤ 2 * (coordMult N W v0.1.1 + 1) := by
    have hsub : (insert v0 W).filter (fun v : CoordIdx N => v.1.1 = v0.1.1) ⊆
        insert v0 (W.filter fun v : CoordIdx N => v.1.1 = v0.1.1) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hins, hvp⟩
      rcases Finset.mem_insert.mp hins with rfl | hvW
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvW, hvp⟩)
    have hc : coordMult N (insert v0 W) v0.1.1 ≤ coordMult N W v0.1.1 + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  by_cases hvP : v0.1.1 ∈ P
  · rw [← Finset.mul_prod_erase P _ hvP, ← Finset.mul_prod_erase P _ hvP]
    have hrest : ∏ p ∈ P.erase v0.1.1, (coordMult N (insert v0 W) p + 1) =
        ∏ p ∈ P.erase v0.1.1, (coordMult N W p + 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hne_eq p (Finset.mem_erase.mp hp).1]
    rw [hrest, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hle_at
  · have heq : ∏ p ∈ P, (coordMult N (insert v0 W) p + 1) =
        ∏ p ∈ P, (coordMult N W p + 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne : p ≠ v0.1.1 := fun h => hvP (h ▸ hp)
      rw [hne_eq p hne]
    dsimp only [P] at heq
    rw [heq]
    omega

/-- Weight identity relating `coordMult N W p` to `∑ v ∈ W, (v.1.1 - 1)`. -/
lemma sum_coordMult_mul_sub_one {N M_cut : ℕ} {W : Finset (CoordIdx N)}
    (hW : W ⊆ bigCoords N M_cut) :
    ∑ p ∈ N.primeFactors.filter (M_cut ≤ ·), coordMult N W p * (p - 1) =
      ∑ v ∈ W, (v.1.1 - 1) := by
  have hmap : ∀ v ∈ W, v.1.1 ∈ N.primeFactors.filter (M_cut ≤ ·) := fun v hv =>
    Finset.mem_filter.mpr ⟨(mem_primeCoords.mp v.2).1, (Finset.mem_filter.mp (hW hv)).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun v => v.1.1 - 1)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∑ v ∈ W.filter (fun v : CoordIdx N => v.1.1 = p), (v.1.1 - 1) =
      ∑ _v ∈ W.filter (fun v : CoordIdx N => v.1.1 = p), (p - 1) :=
    Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]
  rfl

/-- Divisors of `N` allowed at a slot `sl`. -/
def slotDivs (N M_cut : ℕ) (sl : Finset (CoordIdx N) × Option (CoordIdx N)) : Finset ℕ :=
  N.divisors.filter fun m => divBigCoords N M_cut m ⊆ slotAllowed sl

/-- Every allowed divisor factors into `smallDivs N M_cut × bigDivsIn N M_cut (slotAllowed sl)`,
giving `|slotDivs N M_cut sl| ≤ 2 * dSmall N M_cut * dBig N M_cut sl.1`. -/
lemma card_slotDivs_le {N M_cut : ℕ} (hN : 0 < N)
    (sl : Finset (CoordIdx N) × Option (CoordIdx N)) :
    (slotDivs N M_cut sl).card ≤ 2 * dSmall N M_cut * dBig N M_cut sl.1 := by
  have hsub : slotDivs N M_cut sl ⊆
      (smallDivs N M_cut ×ˢ bigDivsIn N M_cut (slotAllowed sl)).image (fun p => p.1 * p.2) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmN, hmW⟩
    have hmdvd : m ∣ N := (Nat.mem_divisors.mp hmN).1
    have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hN.ne' hmdvd
    let ms := ∏ p ∈ m.primeFactors.filter (· < M_cut), p ^ m.factorization p
    let mb := ∏ p ∈ m.primeFactors.filter (M_cut ≤ ·), p ^ m.factorization p
    have hprod : ms * mb = m := by
      have hdisj : Disjoint (m.primeFactors.filter (· < M_cut))
          (m.primeFactors.filter (M_cut ≤ ·)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : m.primeFactors.filter (· < M_cut) ∪ m.primeFactors.filter (M_cut ≤ ·) =
          m.primeFactors := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hlt : p < M_cut
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, by omega⟩
      dsimp only [ms, mb]
      rw [← Finset.prod_union hdisj, hunion]
      have := Nat.prod_factorization_pow_eq_self hm0
      simpa [Finsupp.prod, Nat.support_factorization] using this
    have hms_dvd : ms ∣ N := dvd_trans ⟨mb, hprod.symm⟩ hmdvd
    have hmb_dvd : mb ∣ N := dvd_trans ⟨ms, by rw [mul_comm]; exact hprod.symm⟩ hmdvd
    have hms_pf : ∀ p ∈ ms.primeFactors, p < M_cut := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ ms := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hp_eq_q : p = q :=
        (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hp_eq_q ▸ (Finset.mem_filter.mp hq).2
    have hmb_pf : ∀ p ∈ mb.primeFactors, M_cut ≤ p := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ mb := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hp_eq_q : p = q :=
        (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hp_eq_q ▸ (Finset.mem_filter.mp hq).2
    have hmb_sub : divBigCoords N M_cut mb ⊆ slotAllowed sl := by
      intro v hv
      apply hmW
      rcases Finset.mem_filter.mp hv with ⟨hvbig, hvlt⟩
      refine Finset.mem_filter.mpr ⟨hvbig, lt_of_lt_of_le hvlt ?_⟩
      have hmb_dvd_m : mb ∣ m := ⟨ms, by rw [mul_comm]; exact hprod.symm⟩
      have hmb0 : mb ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hmb_dvd_m
      exact (Nat.factorization_le_iff_dvd hmb0 hm0).mpr hmb_dvd_m v.1.1
    exact Finset.mem_image.mpr ⟨(ms, mb), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hms_dvd, hN.ne'⟩, hms_pf⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmb_dvd, hN.ne'⟩, hmb_pf, hmb_sub⟩⟩, hprod⟩
  have hdBig_sl : dBig N M_cut (slotAllowed sl) ≤ 2 * dBig N M_cut sl.1 := by
    cases h2 : sl.2 with
    | none =>
      simp only [slotAllowed, h2]
      omega
    | some v0 =>
      simp only [slotAllowed, h2]
      exact dBig_insert_le N M_cut sl.1 v0
  calc (slotDivs N M_cut sl).card
      ≤ ((smallDivs N M_cut ×ˢ bigDivsIn N M_cut (slotAllowed sl)).image (fun p => p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (smallDivs N M_cut ×ˢ bigDivsIn N M_cut (slotAllowed sl)).card := Finset.card_image_le
    _ = (smallDivs N M_cut).card * (bigDivsIn N M_cut (slotAllowed sl)).card := Finset.card_product _ _
    _ ≤ dSmall N M_cut * dBig N M_cut (slotAllowed sl) :=
        Nat.mul_le_mul (card_smallDivs_le hN) (card_bigDivsIn_le hN _)
    _ ≤ dSmall N M_cut * (2 * dBig N M_cut sl.1) := Nat.mul_le_mul_left _ hdBig_sl
    _ = 2 * dSmall N M_cut * dBig N M_cut sl.1 := by ring

/-- Decode a fixed-width single-round table `f : Fin B → Option ({v // v ∈ V} × Fin (k + 1))`
back to a round spec `(seq, cnts)`. -/
def decodeRound {α : Type*} {V : Finset α} {B k : ℕ}
    (f : Fin B → Option ({v : α // v ∈ V} × Fin (k + 1))) : List α × List ℕ :=
  let pairs := (List.finRange B).filterMap f
  (pairs.map fun x => x.1.1, pairs.map fun x => x.2.val)

/-- Encode a round spec `(seq, cnts)` with `seq.length ≤ B`, `∀ v ∈ seq, v ∈ V`,
`cnts.length = seq.length`, `∀ c ∈ cnts, c ≤ k` into a fixed-width table. -/
def encodeRound {α : Type*} {V : Finset α} {B k : ℕ}
    (seq : List α) (cnts : List ℕ)
    (hseqV : ∀ v ∈ seq, v ∈ V)
    (hcnt_len : cnts.length = seq.length)
    (hcnt_le : ∀ c ∈ cnts, c ≤ k) :
    Fin B → Option ({v : α // v ∈ V} × Fin (k + 1)) :=
  fun i =>
    if h : i.val < seq.length then
      some (⟨seq[i.val]'h, hseqV _ (List.getElem_mem h)⟩,
        ⟨cnts[i.val]'(by omega), Nat.lt_succ_of_le (hcnt_le _ (List.getElem_mem (by omega)))⟩)
    else none

lemma decodeRound_encodeRound {α : Type*} {V : Finset α} {B k : ℕ}
    (seq : List α) (cnts : List ℕ)
    (hlen : seq.length ≤ B)
    (hseqV : ∀ v ∈ seq, v ∈ V)
    (hcnt_len : cnts.length = seq.length)
    (hcnt_le : ∀ c ∈ cnts, c ≤ k) :
    decodeRound (encodeRound (B := B) (k := k) seq cnts hseqV hcnt_len hcnt_le) = (seq, cnts) := by
  let f := encodeRound (B := B) (k := k) seq cnts hseqV hcnt_len hcnt_le
  have hfilter : (List.finRange B).filterMap f =
      (List.finRange seq.length).map fun i =>
        (⟨seq[i.val]'i.isLt, hseqV _ (List.getElem_mem i.isLt)⟩,
         ⟨cnts[i.val]'(by omega), Nat.lt_succ_of_le (hcnt_le _ (List.getElem_mem (by omega)))⟩) := by
    have hsplit : List.finRange B =
        (List.finRange seq.length).map (Fin.castLE hlen) ++
        ((List.finRange B).drop seq.length) := by
      refine List.ext_getElem ?_ ?_
      · simp [hlen]
      · intro j hj1 hj2
        rw [List.getElem_finRange]
        by_cases hlt : j < seq.length
        · rw [List.getElem_append_left (by simp [hlt])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_drop, List.getElem_finRange]
          apply Fin.ext
          dsimp
          omega
    rw [hsplit, List.filterMap_append, List.filterMap_map]
    have h1 : (List.finRange seq.length).filterMap (f ∘ Fin.castLE hlen) =
        (List.finRange seq.length).map fun i =>
          (⟨seq[i.val]'i.isLt, hseqV _ (List.getElem_mem i.isLt)⟩,
           ⟨cnts[i.val]'(by omega), Nat.lt_succ_of_le (hcnt_le _ (List.getElem_mem (by omega)))⟩) := by
      rw [← List.filterMap_eq_map]
      refine List.filterMap_congr fun i _ => ?_
      simp [f, encodeRound, i.isLt]
    have h2 : ((List.finRange B).drop seq.length).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      rw [List.getElem_drop, List.getElem_finRange]
      have hge : ¬ (seq.length + j < seq.length) := by omega
      simp [f, encodeRound, hge]
    rw [h1, h2, List.append_nil]
  unfold decodeRound
  dsimp only
  rw [hfilter, List.map_map, List.map_map]
  ext1
  · refine List.ext_getElem (by simp) fun j hj1 hj2 => by simp
  · refine List.ext_getElem (by simp [hcnt_len]) fun j hj1 hj2 => by simp

/-- Decode a fixed-width sequence of round tables into `List (List α × List ℕ)`. -/
def decodeRounds {α : Type*} {V : Finset α} {B k S_max : ℕ}
    (g : Fin S_max → Option (Fin B → Option ({v : α // v ∈ V} × Fin (k + 1)))) :
    List (List α × List ℕ) :=
  ((List.finRange S_max).filterMap g).map decodeRound

lemma decodeRounds_surjective {α : Type*} {V : Finset α} {B k S_max : ℕ}
    (roundSpecs : List (List α × List ℕ))
    (hs : roundSpecs.length ≤ S_max)
    (hspec : ∀ p ∈ roundSpecs, p.1.length ≤ B ∧ (∀ v ∈ p.1, v ∈ V) ∧
      p.2.length = p.1.length ∧ ∀ c ∈ p.2, c ≤ k) :
    ∃ g : Fin S_max → Option (Fin B → Option ({v : α // v ∈ V} × Fin (k + 1))),
      decodeRounds g = roundSpecs := by
  let g : Fin S_max → Option (Fin B → Option ({v : α // v ∈ V} × Fin (k + 1))) := fun i =>
    if h : i.val < roundSpecs.length then
      let p := roundSpecs[i.val]'h
      let hp := hspec p (List.getElem_mem h)
      some (encodeRound (B := B) (k := k) p.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2)
    else none
  refine ⟨g, ?_⟩
  unfold decodeRounds
  have hsplit : List.finRange S_max =
      (List.finRange roundSpecs.length).map (Fin.castLE hs) ++
      ((List.finRange S_max).drop roundSpecs.length) := by
    refine List.ext_getElem ?_ ?_
    · simp [hs]
    · intro j hj1 hj2
      rw [List.getElem_finRange]
      by_cases hlt : j < roundSpecs.length
      · rw [List.getElem_append_left (by simp [hlt])]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_drop, List.getElem_finRange]
        apply Fin.ext; dsimp; omega
  rw [hsplit, List.filterMap_append, List.filterMap_map]
  have h2 : ((List.finRange S_max).drop roundSpecs.length).filterMap g = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    rw [List.getElem_drop, List.getElem_finRange]
    have hge : ¬ (roundSpecs.length + j < roundSpecs.length) := by omega
    simp [g, hge]
  rw [h2, List.append_nil]
  have h1 : (List.finRange roundSpecs.length).filterMap (g ∘ Fin.castLE hs) =
      (List.finRange roundSpecs.length).map fun i =>
        let p := roundSpecs[i.val]'i.isLt
        let hp := hspec p (List.getElem_mem i.isLt)
        encodeRound (B := B) (k := k) p.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2 := by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun i _ => ?_
    simp [g, i.isLt]
  rw [h1, List.map_map]
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
  have hp := hspec (roundSpecs[j]'hj2) (List.getElem_mem hj2)
  exact decodeRound_encodeRound _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-- Every slot in `roundSlots seq cnts` has `sl.1 ⊆ V_big` when `∀ v ∈ seq, v ∈ V_big`. -/
lemma roundSlots_fst_subset {ι : Type*} [DecidableEq ι] {V_big : Finset ι}
    {seq : List ι} {cnts : List ℕ} (hseqV : ∀ v ∈ seq, v ∈ V_big) :
    ∀ sl ∈ roundSlots seq cnts, sl.1 ⊆ V_big := by
  intro sl hsl
  unfold roundSlots at hsl
  rcases List.mem_append.mp hsl with h1 | h2
  · rw [List.mem_flatMap] at h1
    obtain ⟨i, hi, hrep⟩ := h1
    have hi' : i < seq.length := List.mem_range.mp hi
    simp only [hi', ↓reduceDIte, List.mem_replicate] at hrep
    rw [hrep.2]
    intro v hv
    exact hseqV v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  · rw [List.mem_singleton.mp h2]
    intro v hv
    exact hseqV v (List.mem_toFinset.mp hv)

/-- Every slot in `allSlots roundSpecs W_all tailLen` has `sl.1 ⊆ V_big`. -/
lemma allSlots_fst_subset {ι : Type*} [DecidableEq ι] {V_big : Finset ι}
    {roundSpecs : List (List ι × List ℕ)} {W_all : Finset ι} {tailLen : ℕ}
    (hspecs : ∀ p ∈ roundSpecs, ∀ v ∈ p.1, v ∈ V_big)
    (hWall : W_all ⊆ V_big) :
    ∀ sl ∈ allSlots roundSpecs W_all tailLen, sl.1 ⊆ V_big := by
  intro sl hsl
  unfold allSlots at hsl
  rcases List.mem_append.mp hsl with h1 | h2
  · rw [List.mem_flatMap] at h1
    obtain ⟨p, hp, hpsl⟩ := h1
    exact roundSlots_fst_subset (hspecs p hp) sl hpsl
  · rw [(List.mem_replicate.mp h2).2]
    exact hWall


/-- Candidate supports for a full catalogue, with a bound on work before and
after checking the structural conditions on the descriptions. All inputs are
natural numbers. There are no primorial or factorial period subsets. -/
def packet (k M_cut C K : ℕ) : ℕ × (Unit → Finset (Finset ℕ)) := by
  let B := k / (M_cut - 1)
  let S_max := k / K
  let GoodN : Finset ℕ := (Finset.Icc 1 (2 ^ k)).filter fun N =>
    1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k
  let RoundEnc (N : ℕ) :=
    Fin S_max → Option (Fin B → Option ({v : CoordIdx N // v ∈ bigCoords N M_cut} × Fin (k + 1)))
  let SubBig (N : ℕ) := {W : Finset (CoordIdx N) // W ⊆ bigCoords N M_cut}
  let MetaType := Σ N : {N : ℕ // N ∈ GoodN}, RoundEnc N.1 × SubBig N.1
  let metaRounds (m : MetaType) : List (List (CoordIdx m.1.1) × List ℕ) :=
    decodeRounds m.2.1
  let metaR (m : MetaType) : ℕ := ((metaRounds m).map roundSize).sum
  let metaSlots (m : MetaType) : List (Finset (CoordIdx m.1.1) × Option (CoordIdx m.1.1)) :=
    allSlots (metaRounds m) m.2.2.1 (k - metaR m)
  let ValidMeta (m : MetaType) : Prop :=
    metaR m ≤ k ∧
    ∀ i : Fin k,
      let t := i.1
      let ht : t < k := i.2
      let sl := (metaSlots m)[t]'(by
        dsimp only [metaSlots]; rw [allSlots_length]; change metaR m + (k - metaR m) > t; omega)
      sl.1 ⊆ bigCoords m.1.1 M_cut ∧
      (t < metaR m → ∑ v ∈ sl.1, v.1.1 ≤ t + B * C) ∧
      (metaR m ≤ t → ∑ v ∈ sl.1, v.1.1 ≤ metaR m + B * (C + K) + B ^ 2)
  let _ : DecidablePred ValidMeta := fun m => by unfold ValidMeta; dsimp only; infer_instance
  let ValidMetaType := {m : MetaType // ValidMeta m}
  let metaSlot (m : ValidMetaType) (t : Fin k) :
      Finset (CoordIdx m.1.1.1) × Option (CoordIdx m.1.1.1) :=
    (metaSlots m.1)[t.val]'(by
      have hR := m.2.1
      dsimp only [metaSlots]; rw [allSlots_length]; change metaR m.1 + (k - metaR m.1) > t.val; omega)
  let Code := Σ m : ValidMetaType, (t : Fin k) → {d : ℕ // d ∈ slotDivs m.1.1.1 M_cut (metaSlot m t)}
  let decode : Code → Finset ℕ := fun c => Finset.univ.image fun t : Fin k => (c.2 t).1
  let castSize := ∑ m : ValidMetaType,
    ∏ t : Fin k, (slotDivs m.1.1.1 M_cut (metaSlot m t)).card
  exact (max castSize (Fintype.card MetaType), fun _ => Finset.univ.image decode)

theorem packet_ok {k M_cut C K : ℕ} (hM2 : 2 ≤ M_cut) (hC2 : 2 ≤ C)
    (hCsq : k < (C - 1) ^ 2) (hK1 : 1 ≤ K) :
    {M : Finset ℕ | Erdos1189.IsIrreducibleCoveringSet M ∧ M.card = k} ⊆
      ((packet k M_cut C K).2 () : Set (Finset ℕ)) ∧
    Erdos1189.irreducibleCount k ≤ (packet k M_cut C K).1 ∧
    ((packet k M_cut C K).2 ()).card ≤ (packet k M_cut C K).1 := by
  let B := k / (M_cut - 1)
  let S_max := k / K
  let GoodN : Finset ℕ := (Finset.Icc 1 (2 ^ k)).filter fun N =>
    1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k
  let RoundEnc (N : ℕ) :=
    Fin S_max → Option (Fin B → Option ({v : CoordIdx N // v ∈ bigCoords N M_cut} × Fin (k + 1)))
  let SubBig (N : ℕ) := {W : Finset (CoordIdx N) // W ⊆ bigCoords N M_cut}
  let MetaType := Σ N : {N : ℕ // N ∈ GoodN}, RoundEnc N.1 × SubBig N.1
  let metaRounds (m : MetaType) : List (List (CoordIdx m.1.1) × List ℕ) :=
    decodeRounds m.2.1
  let metaR (m : MetaType) : ℕ := ((metaRounds m).map roundSize).sum
  let metaSlots (m : MetaType) : List (Finset (CoordIdx m.1.1) × Option (CoordIdx m.1.1)) :=
    allSlots (metaRounds m) m.2.2.1 (k - metaR m)
  let ValidMeta (m : MetaType) : Prop :=
    metaR m ≤ k ∧
    ∀ i : Fin k,
      let t := i.1
      let ht : t < k := i.2
      let sl := (metaSlots m)[t]'(by
        dsimp only [metaSlots]; rw [allSlots_length]; change metaR m + (k - metaR m) > t; omega)
      sl.1 ⊆ bigCoords m.1.1 M_cut ∧
      (t < metaR m → ∑ v ∈ sl.1, v.1.1 ≤ t + B * C) ∧
      (metaR m ≤ t → ∑ v ∈ sl.1, v.1.1 ≤ metaR m + B * (C + K) + B ^ 2)
  let _ : DecidablePred ValidMeta := fun m => by unfold ValidMeta; dsimp only; infer_instance
  let ValidMetaType := {m : MetaType // ValidMeta m}
  let metaSlot (m : ValidMetaType) (t : Fin k) :
      Finset (CoordIdx m.1.1.1) × Option (CoordIdx m.1.1.1) :=
    (metaSlots m.1)[t.val]'(by
      have hR := m.2.1
      dsimp only [metaSlots]; rw [allSlots_length]; change metaR m.1 + (k - metaR m.1) > t.val; omega)
  let Code := Σ m : ValidMetaType, (t : Fin k) → {d : ℕ // d ∈ slotDivs m.1.1.1 M_cut (metaSlot m t)}
  let decode : Code → Finset ℕ := fun c => Finset.univ.image fun t : Fin k => (c.2 t).1
  -- Step 1: Show every irreducible covering set `M` of size `k` is in `Finset.univ.image decode`!
  have hcov : {M : Finset ℕ | Erdos1189.IsIrreducibleCoveringSet M ∧ M.card = k} ⊆
      ((Finset.univ.image decode : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro M hM
    rcases hM with ⟨irr, hMcard⟩
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    obtain ⟨A, hA, hAcard, hAimg⟩ := normalized_family irr
    obtain ⟨hNpos, hdvdN, hbox_card, hbox_min, _⟩ := minimalSys_to_minCover hA
    set N := (A.image Prod.fst).lcm id
    have hNeq : N = M.lcm id := by dsimp only [N]; rw [hAimg]
    obtain ⟨_, hsimp⟩ := simpson_lcm_bound irr
    rw [← hNeq, hMcard] at hsimp
    have hNlcm : N ≤ 2 ^ k := by
      calc N = M.lcm id := hNeq
        _ ≤ 2 ^ (M.card - 1) := lcm_le_two_pow irr
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hNgood : N ∈ GoodN := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hNpos, hNlcm⟩, hsimp⟩
    let A_box := A.image fun p => arithHPlane N p.1 p.2
    have hAbox_card : A_box.card = k := by rw [hbox_card, hAcard, hMcard]
    have hVbig_le : (bigCoords N M_cut).card ≤ B := bigCoords_card_le hM2 hsimp
    obtain ⟨roundSpecs, R_card, W_all, ordA, hlenK, hRsum, hRle, hspecs, hWall_sub,
        hord_nod, hord_len, hord_fin, hord_inv⟩ :=
      iterated_round_decomp hbox_min (bigCoords N M_cut) hC2 (by omega : A_box.card < (C - 1) ^ 2) hK1
    rw [hAbox_card] at hRle hord_len hspecs hord_inv
    have hs_le : roundSpecs.length ≤ S_max := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < K)]
      omega
    have hspec_enc : ∀ p ∈ roundSpecs, p.1.length ≤ B ∧ (∀ v ∈ p.1, v ∈ bigCoords N M_cut) ∧
        p.2.length = p.1.length ∧ ∀ c ∈ p.2, c ≤ k := by
      intro p hp
      rcases hspecs p hp with ⟨hnod, hsub, hlen2, hcle⟩
      have hlen1 : p.1.length ≤ B := by
        calc p.1.length = p.1.toFinset.card := (List.toFinset_card_of_nodup hnod).symm
          _ ≤ (bigCoords N M_cut).card := Finset.card_le_card (fun v hv => hsub v (List.mem_toFinset.mp hv))
          _ ≤ B := hVbig_le
      exact ⟨hlen1, hsub, hlen2, hcle⟩
    obtain ⟨g, hg_dec⟩ := decodeRounds_surjective roundSpecs hs_le hspec_enc
    let m0 : MetaType := ⟨⟨N, hNgood⟩, (g, ⟨W_all, hWall_sub⟩)⟩
    have hm0_rounds : metaRounds m0 = roundSpecs := hg_dec
    have hm0_R : metaR m0 = R_card := by
      dsimp only [metaR]; rw [hm0_rounds, ← hRsum]
    have hm0_slots : metaSlots m0 = allSlots roundSpecs W_all (k - R_card) := by
      dsimp only [metaSlots]; rw [hm0_rounds, hm0_R]
    have hm0_valid : ValidMeta m0 := by
      refine ⟨by omega, ?_⟩
      intro i
      let t := i.val
      have ht : t < k := i.isLt
      have hsl_eq : (metaSlots m0)[t]'(by
          dsimp only [metaSlots]; rw [allSlots_length]; change metaR m0 + (k - metaR m0) > t; omega) =
          (allSlots roundSpecs W_all (k - R_card))[t]'(by rw [allSlots_length]; omega) := by
        simp only [hm0_slots]
      have hinv := hord_inv t (by rw [allSlots_length]; omega) (by omega)
      have hsub_sl : ((allSlots roundSpecs W_all (k - R_card))[t]'(by rw [allSlots_length]; omega)).1 ⊆
          bigCoords N M_cut :=
        allSlots_fst_subset (fun p hp => (hspecs p hp).2.1) hWall_sub _ (List.getElem_mem _)
      dsimp only
      rw [hsl_eq]
      refine ⟨hsub_sl, fun hlt => ?_, fun hge => ?_⟩
      · have h1 : ∑ v ∈ ((allSlots roundSpecs W_all (k - R_card))[t]'(by rw [allSlots_length]; omega)).1,
            v.1.1 ≤ t + (bigCoords N M_cut).card * C := by
          simpa only [Fintype.card_fin] using hinv.2.1 (by omega)
        have hmul : (bigCoords N M_cut).card * C ≤ B * C := Nat.mul_le_mul_right C hVbig_le
        exact h1.trans (Nat.add_le_add_left hmul t)
      · have h2 : ∑ v ∈ ((allSlots roundSpecs W_all (k - R_card))[t]'(by rw [allSlots_length]; omega)).1,
            v.1.1 ≤ R_card + (bigCoords N M_cut).card * (C + K) + (bigCoords N M_cut).card ^ 2 := by
          simpa only [Fintype.card_fin] using hinv.2.2 (by omega)
        have hmul1 : (bigCoords N M_cut).card * (C + K) ≤ B * (C + K) :=
          Nat.mul_le_mul_right _ hVbig_le
        have hmul2 : (bigCoords N M_cut).card ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hVbig_le 2
        rw [hm0_R]
        exact h2.trans (Nat.add_le_add (Nat.add_le_add_left hmul1 R_card) hmul2)
    -- Recover the unique `(m, a) ∈ A` for each `H ∈ A_box`
    have hinjA : Set.InjOn (fun p : ℕ × ℤ => arithHPlane N p.1 p.2) A := by
      have h := hbox_card
      exact (Finset.card_image_iff).mp h
    let pickA : (t : Fin k) → {p : ℕ × ℤ // p ∈ A ∧ arithHPlane N p.1 p.2 = ordA[t.val]'(by omega)} :=
      fun t =>
        have hmem : ordA[t.val]'(by omega) ∈ A_box := by
          dsimp only [A_box]
          rw [← hord_fin, List.mem_toFinset]; exact List.getElem_mem _
        let hEx := Finset.mem_image.mp hmem
        ⟨Classical.choose hEx, Classical.choose_spec hEx⟩
    let mFn : (t : Fin k) → {d : ℕ // d ∈ slotDivs N M_cut (metaSlot ⟨m0, hm0_valid⟩ t)} :=
      fun t =>
        let p := (pickA t).1
        have hpA : p ∈ A := (pickA t).2.1
        have hpH : arithHPlane N p.1 p.2 = ordA[t.val]'(by omega) := (pickA t).2.2
        have hp_div : p.1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨hdvdN p hpA, hNpos.ne'⟩
        have hp_sub : divBigCoords N M_cut p.1 ⊆ slotAllowed (metaSlot ⟨m0, hm0_valid⟩ t) := by
          rw [← arithHPlane_fixed_inter_bigCoords N M_cut p.1 p.2, hpH]
          have h1 := (hord_inv t.val (by rw [allSlots_length]; omega) (by omega)).1
          have hsl_eq : metaSlot ⟨m0, hm0_valid⟩ t =
              (allSlots roundSpecs W_all (k - R_card))[t.val]'(by rw [allSlots_length]; omega) := by
            dsimp only [metaSlot]; simp only [hm0_slots]
          rw [hsl_eq]
          exact h1
        ⟨p.1, Finset.mem_filter.mpr ⟨hp_div, hp_sub⟩⟩
    refine ⟨⟨⟨m0, hm0_valid⟩, mFn⟩, ?_⟩
    -- Prove `decode ⟨⟨m0, hm0_valid⟩, mFn⟩ = M`!
    ext m
    simp only [decode, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      rw [← hAimg]
      exact Finset.mem_image_of_mem Prod.fst (pickA t).2.1
    · intro hmM
      rw [← hAimg] at hmM
      obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hmM
      have hH_mem : arithHPlane N p.1 p.2 ∈ ordA := by
        rw [← List.mem_toFinset, hord_fin]
        exact Finset.mem_image_of_mem _ hpA
      obtain ⟨t, ht, hord_eq⟩ := List.getElem_of_mem hH_mem
      refine ⟨⟨t, by omega⟩, ?_⟩
      have hqA := (pickA ⟨t, by omega⟩).2.1
      have hqH := (pickA ⟨t, by omega⟩).2.2
      have hpq : (pickA ⟨t, by omega⟩).1 = p := hinjA hqA hpA (hqH.trans hord_eq)
      exact congrArg Prod.fst hpq
  -- Step 2: Bound `irreducibleCount k ≤ Fintype.card Code`!
  have hncard_le : Erdos1189.irreducibleCount k ≤ Fintype.card Code := by
    calc Erdos1189.irreducibleCount k
        = ({M : Finset ℕ | Erdos1189.IsIrreducibleCoveringSet M ∧ M.card = k}).ncard := rfl
      _ ≤ ((Finset.univ.image decode : Finset (Finset ℕ)) : Set (Finset ℕ)).ncard :=
          Set.ncard_le_ncard hcov (Finset.finite_toSet _)
      _ = (Finset.univ.image decode).card := Set.ncard_coe_finset _
      _ ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
      _ = Fintype.card Code := Finset.card_univ
  have small : (Finset.univ.image decode).card ≤ Fintype.card Code :=
    Finset.card_image_le.trans_eq Finset.card_univ
  let castSize := ∑ m : ValidMetaType,
    ∏ t : Fin k, (slotDivs m.1.1.1 M_cut (metaSlot m t)).card
  have size_eq : castSize = Fintype.card Code := by
    dsimp only [Code, castSize]
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun t _ => (Fintype.card_coe _).symm
  have le : Fintype.card Code ≤ (packet k M_cut C K).1 :=
    size_eq.symm.le.trans (le_max_left _ (Fintype.card MetaType))
  exact ⟨hcov, hncard_le.trans le, small.trans le⟩

/-- Upper bound on the code itself, including rejected descriptions. -/
theorem packet_bound
    {k M_cut C K : ℕ}  (hM2 : 2 ≤ M_cut)
    {F_small : ℝ} (hFs1 : 1 ≤ F_small)
    {F_big : ℕ → ℝ} (hFb1 : ∀ x, 1 ≤ F_big x)
    (h_small : ∀ N, 0 < N → 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k →
      (dSmall N M_cut : ℝ) ≤ F_small)
    (h_big : ∀ N, 0 < N → 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k →
      ∀ W : Finset (CoordIdx N), W ⊆ bigCoords N M_cut → ∀ x : ℕ,
      (∑ p ∈ N.primeFactors.filter (M_cut ≤ ·), coordMult N W p * (p - 1)) ≤ x →
      (dBig N M_cut W : ℝ) ≤ F_big x) :
    let B := k / (M_cut - 1)
    let S_max := k / K
    ((packet k M_cut C K).1 : ℝ) ≤
      (2 : ℝ) ^ k *
      ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) *
      (2 : ℝ) ^ B *
      (2 * F_small) ^ k *
      (∑ R ∈ Finset.range (k + 1),
        (∏ t ∈ Finset.range R, F_big (t + B * C)) *
        (F_big (R + B * (C + K) + B ^ 2)) ^ (k - R)) := by
  intro B S_max
  have hFs0 : 0 ≤ F_small := le_trans zero_le_one hFs1
  have hFb0 : ∀ x, 0 ≤ F_big x := fun x => le_trans zero_le_one (hFb1 _)
  let GoodN : Finset ℕ := (Finset.Icc 1 (2 ^ k)).filter fun N =>
    1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k
  let RoundEnc (N : ℕ) :=
    Fin S_max → Option (Fin B → Option ({v : CoordIdx N // v ∈ bigCoords N M_cut} × Fin (k + 1)))
  let SubBig (N : ℕ) := {W : Finset (CoordIdx N) // W ⊆ bigCoords N M_cut}
  let MetaType := Σ N : {N : ℕ // N ∈ GoodN}, RoundEnc N.1 × SubBig N.1
  let metaRounds (m : MetaType) : List (List (CoordIdx m.1.1) × List ℕ) :=
    decodeRounds m.2.1
  let metaR (m : MetaType) : ℕ := ((metaRounds m).map roundSize).sum
  let metaSlots (m : MetaType) : List (Finset (CoordIdx m.1.1) × Option (CoordIdx m.1.1)) :=
    allSlots (metaRounds m) m.2.2.1 (k - metaR m)
  let ValidMeta (m : MetaType) : Prop :=
    metaR m ≤ k ∧
    ∀ i : Fin k,
      let t := i.1
      let ht : t < k := i.2
      let sl := (metaSlots m)[t]'(by
        dsimp only [metaSlots]; rw [allSlots_length]; change metaR m + (k - metaR m) > t; omega)
      sl.1 ⊆ bigCoords m.1.1 M_cut ∧
      (t < metaR m → ∑ v ∈ sl.1, v.1.1 ≤ t + B * C) ∧
      (metaR m ≤ t → ∑ v ∈ sl.1, v.1.1 ≤ metaR m + B * (C + K) + B ^ 2)
  let _ : DecidablePred ValidMeta := fun m => by unfold ValidMeta; dsimp only; infer_instance
  let ValidMetaType := {m : MetaType // ValidMeta m}
  let metaSlot (m : ValidMetaType) (t : Fin k) :
      Finset (CoordIdx m.1.1.1) × Option (CoordIdx m.1.1.1) :=
    (metaSlots m.1)[t.val]'(by
      have hR := m.2.1
      dsimp only [metaSlots]; rw [allSlots_length]; change metaR m.1 + (k - metaR m.1) > t.val; omega)
  let Code := Σ m : ValidMetaType, (t : Fin k) → {d : ℕ // d ∈ slotDivs m.1.1.1 M_cut (metaSlot m t)}
  -- Step 3: Evaluate `Fintype.card Code` in `ℝ` and bound each fiber + metadata count!
  set TailSum : ℝ := ∑ R ∈ Finset.range (k + 1),
    (∏ t ∈ Finset.range R, F_big (t + B * C)) *
    (F_big (R + B * (C + K) + B ^ 2)) ^ (k - R)
  have hTail_nonneg : ∀ R ∈ Finset.range (k + 1),
      0 ≤ (∏ t ∈ Finset.range R, F_big (t + B * C)) *
        (F_big (R + B * (C + K) + B ^ 2)) ^ (k - R) := fun R _ =>
    mul_nonneg (Finset.prod_nonneg fun t _ => hFb0 _) (pow_nonneg (hFb0 _) _)
  have hTail0 : 0 ≤ TailSum := Finset.sum_nonneg hTail_nonneg
  have hfiber_le : ∀ m : ValidMetaType,
      ((∏ t : Fin k, (slotDivs m.1.1.1 M_cut (metaSlot m t)).card : ℕ) : ℝ) ≤
        (2 * F_small) ^ k * TailSum := by
    intro m
    have hNmem := Finset.mem_filter.mp m.1.1.2
    have hNpos : 0 < m.1.1.1 := (Finset.mem_Icc.mp hNmem.1).1
    have hNsimp := hNmem.2
    have hRle : metaR m.1 ≤ k := m.2.1
    push_cast
    have hper_t : ∀ t : Fin k,
        ((slotDivs m.1.1.1 M_cut (metaSlot m t)).card : ℝ) ≤
          (2 * F_small) *
            if t.val < metaR m.1 then F_big (t.val + B * C)
            else F_big (metaR m.1 + B * (C + K) + B ^ 2) := by
      intro t
      have hcard := card_slotDivs_le (M_cut := M_cut) hNpos (metaSlot m t)
      have hcardR : ((slotDivs m.1.1.1 M_cut (metaSlot m t)).card : ℝ) ≤
          2 * (dSmall m.1.1.1 M_cut : ℝ) * (dBig m.1.1.1 M_cut (metaSlot m t).1 : ℝ) := by
        exact_mod_cast hcard
      have hsmR : (dSmall m.1.1.1 M_cut : ℝ) ≤ F_small := h_small m.1.1.1 hNpos hNsimp
      have hm_t := m.2.2 t
      have hsub_t : (metaSlot m t).1 ⊆ bigCoords m.1.1.1 M_cut := hm_t.1
      have hwt_le : ∑ p ∈ m.1.1.1.primeFactors.filter (M_cut ≤ ·),
          coordMult m.1.1.1 (metaSlot m t).1 p * (p - 1) ≤
          ∑ v ∈ (metaSlot m t).1, v.1.1 := by
        rw [sum_coordMult_mul_sub_one hsub_t]
        exact Finset.sum_le_sum fun v _ => Nat.sub_le _ _
      have hbgR : (dBig m.1.1.1 M_cut (metaSlot m t).1 : ℝ) ≤
          if t.val < metaR m.1 then F_big (t.val + B * C)
          else F_big (metaR m.1 + B * (C + K) + B ^ 2) := by
        split_ifs with hlt
        · exact h_big m.1.1.1 hNpos hNsimp (metaSlot m t).1 hsub_t _ (hwt_le.trans (hm_t.2.1 hlt))
        · exact h_big m.1.1.1 hNpos hNsimp (metaSlot m t).1 hsub_t _
            (hwt_le.trans (hm_t.2.2 (by omega)))
      calc ((slotDivs m.1.1.1 M_cut (metaSlot m t)).card : ℝ)
          ≤ (2 * (dSmall m.1.1.1 M_cut : ℝ)) * (dBig m.1.1.1 M_cut (metaSlot m t).1 : ℝ) := hcardR
        _ ≤ (2 * F_small) * (if t.val < metaR m.1 then F_big (t.val + B * C)
            else F_big (metaR m.1 + B * (C + K) + B ^ 2)) := by
            refine mul_le_mul (by linarith) hbgR (Nat.cast_nonneg _) (by linarith)
    calc ∏ t : Fin k, ((slotDivs m.1.1.1 M_cut (metaSlot m t)).card : ℝ)
        ≤ ∏ t : Fin k, ((2 * F_small) *
            if t.val < metaR m.1 then F_big (t.val + B * C)
            else F_big (metaR m.1 + B * (C + K) + B ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun t _ => hper_t t)
      _ = (2 * F_small) ^ k * ∏ t ∈ Finset.range k,
            (if t < metaR m.1 then F_big (t + B * C)
             else F_big (metaR m.1 + B * (C + K) + B ^ 2)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          exact Fin.prod_univ_eq_prod_range
            (fun t => if t < metaR m.1 then F_big (t + B * C)
              else F_big (metaR m.1 + B * (C + K) + B ^ 2)) k
      _ = (2 * F_small) ^ k *
            ((∏ t ∈ Finset.range (metaR m.1), F_big (t + B * C)) *
             (F_big (metaR m.1 + B * (C + K) + B ^ 2)) ^ (k - metaR m.1)) := by
          congr 1
          have hsplit : Finset.range k =
              Finset.range (metaR m.1) ∪ (Finset.range k \ Finset.range (metaR m.1)) :=
            (Finset.union_sdiff_of_subset (Finset.range_mono hRle)).symm
          rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
          congr 1
          · refine Finset.prod_congr rfl fun t ht => ite_eq_left (Finset.mem_range.mp ht)
          · have hconst : ∏ t ∈ Finset.range k \ Finset.range (metaR m.1),
                (if t < metaR m.1 then F_big (t + B * C)
                 else F_big (metaR m.1 + B * (C + K) + B ^ 2)) =
                ∏ _t ∈ Finset.range k \ Finset.range (metaR m.1),
                  F_big (metaR m.1 + B * (C + K) + B ^ 2) := by
              refine Finset.prod_congr rfl fun t ht => ?_
              have hnot : ¬ (t < metaR m.1) := by
                have := (Finset.mem_sdiff.mp ht).2
                rw [Finset.mem_range] at this; exact this
              exact ite_eq_right hnot
            rw [hconst, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.range_mono hRle), Finset.card_range, Finset.card_range]
      _ ≤ (2 * F_small) ^ k * TailSum := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
          exact Finset.single_le_sum hTail_nonneg (Finset.mem_range.mpr (by omega))
  -- Step 4: Bound `Fintype.card ValidMetaType ≤ 2^k * (((B+1)*(k+1))^B + 1)^S_max * 2^B`!
  have hmeta_card : (Fintype.card MetaType : ℝ) ≤
      (2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) * (2 : ℝ) ^ B := by
    have h2 : Fintype.card MetaType ≤
        2 ^ k * (((B + 1) * (k + 1)) ^ B + 1) ^ S_max * 2 ^ B := by
      rw [Fintype.card_sigma]
      have hGood_le : (Finset.univ : Finset {N : ℕ // N ∈ GoodN}).card ≤ 2 ^ k := by
        rw [Finset.card_univ, Fintype.card_coe]
        calc GoodN.card ≤ (Finset.Icc 1 (2 ^ k)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ k := by simp
      have hterm : ∀ N : {N : ℕ // N ∈ GoodN},
          Fintype.card (RoundEnc N.1 × SubBig N.1) ≤
            (((B + 1) * (k + 1)) ^ B + 1) ^ S_max * 2 ^ B := by
        intro N
        have hNsimp := (Finset.mem_filter.mp N.2).2
        have hVle : (bigCoords N.1 M_cut).card ≤ B := bigCoords_card_le hM2 hNsimp
        rw [Fintype.card_prod]
        refine Nat.mul_le_mul ?_ ?_
        · dsimp only [RoundEnc]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
              Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
              Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
          refine Nat.pow_le_pow_left ?_ S_max
          refine Nat.add_le_add_right (Nat.pow_le_pow_left ?_ B) 1
          have h1' : (bigCoords N.1 M_cut).card * (k + 1) ≤ B * (k + 1) :=
            Nat.mul_le_mul_right _ hVle
          have h2' : B * (k + 1) + 1 ≤ (B + 1) * (k + 1) := by
            rw [Nat.add_mul, one_mul]; omega
          omega
        · dsimp only [SubBig]
          have heq : Fintype.card {W : Finset (CoordIdx N.1) // W ⊆ bigCoords N.1 M_cut} =
              (bigCoords N.1 M_cut).powerset.card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_powerset.mpr x.2⟩,
              fun x => ⟨x.1, Finset.mem_powerset.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
          rw [heq, Finset.card_powerset]
          exact Nat.pow_le_pow_right (by omega) hVle
      calc ∑ N : {N : ℕ // N ∈ GoodN}, Fintype.card (RoundEnc N.1 × SubBig N.1)
          ≤ ∑ _N : {N : ℕ // N ∈ GoodN}, ((((B + 1) * (k + 1)) ^ B + 1) ^ S_max * 2 ^ B) :=
            Finset.sum_le_sum fun N _ => hterm N
        _ = (Finset.univ : Finset {N : ℕ // N ∈ GoodN}).card *
            ((((B + 1) * (k + 1)) ^ B + 1) ^ S_max * 2 ^ B) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ k * ((((B + 1) * (k + 1)) ^ B + 1) ^ S_max * 2 ^ B) :=
            Nat.mul_le_mul_right _ hGood_le
        _ = 2 ^ k * (((B + 1) * (k + 1)) ^ B + 1) ^ S_max * 2 ^ B := by ring
    exact_mod_cast h2
  -- Step 5: Combine everything!
  let castSize := ∑ m : ValidMetaType,
    ∏ t : Fin k, (slotDivs m.1.1.1 M_cut (metaSlot m t)).card
  have size_eq : castSize = Fintype.card Code := by
    dsimp only [Code, castSize]
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun t _ => (Fintype.card_coe _).symm
  change ((max castSize (Fintype.card MetaType) : ℕ) : ℝ) ≤ _
  rw [size_eq, Nat.cast_max]
  refine max_le ?_ ?_
  · have hmeta_valid : (Fintype.card ValidMetaType : ℝ) ≤ (Fintype.card MetaType : ℝ) :=
      by exact_mod_cast Fintype.card_subtype_le ValidMeta
    calc (Fintype.card Code : ℝ)
      = ∑ m : ValidMetaType, ((∏ t : Fin k, (slotDivs m.1.1.1 M_cut (metaSlot m t)).card : ℕ) : ℝ) := by
          have hc : Fintype.card Code =
              ∑ m : ValidMetaType, ∏ t : Fin k, (slotDivs m.1.1.1 M_cut (metaSlot m t)).card := by
            dsimp only [Code]
            rw [Fintype.card_sigma]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Fintype.card_pi]
            refine Finset.prod_congr rfl fun t _ => Fintype.card_coe _
          rw [hc, Nat.cast_sum]
      _ ≤ ∑ _m : ValidMetaType, ((2 * F_small) ^ k * TailSum) :=
          Finset.sum_le_sum fun m _ => hfiber_le m
      _ = (Fintype.card ValidMetaType : ℝ) * ((2 * F_small) ^ k * TailSum) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) * (2 : ℝ) ^ B) *
            ((2 * F_small) ^ k * TailSum) :=
          mul_le_mul_of_nonneg_right (hmeta_valid.trans hmeta_card) (mul_nonneg (pow_nonneg (by linarith) _) hTail0)
      _ = (2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) * (2 : ℝ) ^ B *
            (2 * F_small) ^ k * TailSum := by ring
  · have h1 : (1 : ℝ) ≤ (2 * F_small) ^ k := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ TailSum := by
      have m := Finset.single_le_sum hTail_nonneg (Finset.mem_range.mpr (by omega : 0 < k+1))
      simpa only [Finset.range_zero, Finset.prod_empty, one_mul, Nat.sub_zero] using
        (le_trans (show (1 : ℝ) ≤ (∏ t ∈ Finset.range 0, F_big (t + B * C)) *
          F_big (0 + B * (C + K) + B ^ 2) ^ (k - 0) by
           rw [Finset.range_zero, Finset.prod_empty, one_mul]; exact one_le_pow₀ (hFb1 _)) m)
    apply le_trans hmeta_card
    exact (le_mul_of_one_le_right (by positivity) h1).trans
      (le_mul_of_one_le_right (by positivity) h2)

/-- The earlier cardinality assertion follows by discarding the code. -/
theorem irreducibleCount_le_explicit
    {k M_cut C K : ℕ} (hk : 1 ≤ k) (hM2 : 2 ≤ M_cut) (hC2 : 2 ≤ C)
    (hCsq : k < (C - 1) ^ 2) (hK1 : 1 ≤ K)
    {F_small : ℝ} (_hFs0 : 0 ≤ F_small)
    {F_big : ℕ → ℝ} (_hFb0 : ∀ x, 0 ≤ F_big x)
    (h_small : ∀ N, 0 < N → 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k →
      (dSmall N M_cut : ℝ) ≤ F_small)
    (h_big : ∀ N, 0 < N → 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k →
      ∀ W : Finset (CoordIdx N), W ⊆ bigCoords N M_cut → ∀ x : ℕ,
      (∑ p ∈ N.primeFactors.filter (M_cut ≤ ·), coordMult N W p * (p - 1)) ≤ x →
      (dBig N M_cut W : ℝ) ≤ F_big x) :
    let B := k / (M_cut - 1)
    let S_max := k / K
    (Erdos1189.irreducibleCount k : ℝ) ≤
      (2 : ℝ) ^ k *
      ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) *
      (2 : ℝ) ^ B *
      (2 * F_small) ^ k *
      (∑ R ∈ Finset.range (k + 1),
        (∏ t ∈ Finset.range R, F_big (t + B * C)) *
        (F_big (R + B * (C + K) + B ^ 2)) ^ (k - R)) := by
  have s₁ : 1 ≤ F_small := by
    simpa [dSmall] using h_small 1 one_pos (by simpa using hk)
  have b₁ : ∀ x, 1 ≤ F_big x := fun x => by
    simpa [dBig] using h_big 1 one_pos (by simpa using hk) ∅ (Finset.empty_subset _) x (by simp)
  have lo : (Erdos1189.irreducibleCount k : ℝ) ≤ (packet k M_cut C K).1 := by
    exact_mod_cast (packet_ok hM2 hC2 hCsq hK1).2.1
  exact lo.trans (packet_bound (C:=C) (K:=K) hM2 s₁ b₁ h_small h_big)

end CountingInjection

end Erdos1189BBMST
