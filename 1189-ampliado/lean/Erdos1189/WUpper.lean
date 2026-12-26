/-
SPDX-License-Identifier: Apache-2.0
Adapted 24 December 2026 for Lean 4.34.1, with narrower imports, file
boundaries and changes to proofs. We now bound the whole selected packet
and deduce the original upper theorem as a corollary. Source lines 5636--7362 of
Raditya Muhyidin Wijaya, Counting irreducible covering sets by prime extensions,
v1.0, 20 December 2026, https://doi.org/10.5281/zenodo.25438616.
The upper bound is credited in that deposit to @gdyan2022, the PNT component
to PrimeNumberTheoremAnd and @ldy985. The lower bound credits Star Fleet Math
and Wouter van Doorn for the frame. See the accompanying notices.
-/
import Erdos1189.WWiener
import Erdos1189.Schedule
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Definition from Formal Conjectures, file 1189 (namespace made explicit).
noncomputable def Erdos1189.bbmstTau : ℝ :=
  ∑' t : ℕ, Real.log (((t : ℝ) + 2) / ((t : ℝ) + 1)) ^ 2

/- Section 5: PNT Prime-Counting Bound, Discrete Prime-Sum Lemma, Lagrange Divisor Bounds,
   Discrete 2/3 Integral Bound, and Final BBMST Asymptotic Proof. -/

namespace Erdos1189BBMST

open Finset Real Filter
open scoped Classical

section AnalyticBounds

/-- Helper identity: `a / √(a * b) = √(a / b)` for `a, b > 0`. -/
lemma div_sqrt_mul_eq_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / Real.sqrt (a * b) = Real.sqrt (a / b) := by
  rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [hsa, hsb]
  exact (Real.sq_sqrt ha.le).symm

/-- Helper identity: `√(a * b) / b = √(a / b)` for `a, b > 0`. -/
lemma sqrt_mul_div_eq_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) / b = Real.sqrt (a / b) := by
  rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [hsb]
  exact Real.sq_sqrt hb.le

/-- Finite set of primes `≤ n`. -/
def primesLE (n : ℕ) : Finset ℕ := (Finset.Iic n).filter Nat.Prime

/-- PNT upper bound on `π(x)`: for every `δ > 0`, eventually `|primesLE ⌊x⌋₊| ≤ (1 + δ) * x / log x`. -/
lemma primeCounting_upper_pnt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      ((primesLE ⌊x⌋₊).card : ℝ) ≤ (1 + δ) * (x / Real.log x) := by
  let u : ℝ := min (δ / 4) (1 / 4)
  have hu_pos : 0 < u := lt_min (by linarith) (by norm_num)
  have hu_le : u ≤ 1 / 4 := min_le_right _ _
  have hu_d : u ≤ δ / 4 := min_le_left _ _
  -- From `chebyshev_asymptotic : θ ~[atTop] id`, eventually `θ x ≤ (1 + u) * x`.
  have htheta : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ (1 + u) * x := by
    have hlim : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne')).mp
        _root_.chebyshev_asymptotic
    have hev := hlim.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + u))
    filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hdiv : Chebyshev.theta x / x < 1 + u := hx
    exact ((div_lt_iff₀ (by linarith : (0 : ℝ) < x)).mp hdiv).le
  -- `log (log x) / log x → 0`
  have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (nhds 0) :=
    ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop).congr'
      (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; simp [Function.comp_apply])
  have hev_loglog : ∀ᶠ x : ℝ in atTop, 2 * Real.log (Real.log x) ≤ u * Real.log x := by
    have hev := hloglog.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < u / 2))
    filter_upwards [hev, eventually_gt_atTop (Real.exp 1)] with x hx hx1
    have hlog_pos : 0 < Real.log x := by
      have : 1 < Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hx1
      linarith
    have h1 : Real.log (Real.log x) / Real.log x < u / 2 := hx
    have h2 : Real.log (Real.log x) < (u / 2) * Real.log x := (div_lt_iff₀ hlog_pos).mp h1
    linarith
  have hev_invlog : ∀ᶠ x : ℝ in atTop, 1 / Real.log x ≤ u := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hev := h1.eventually (Iio_mem_nhds hu_pos)
    filter_upwards [hev] with x hx
    rw [one_div]; exact le_of_lt hx
  have hev_xlog2 : ∀ᶠ x : ℝ in atTop, Real.exp 1 < x / (Real.log x) ^ 2 := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hsq : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (nhds 0) := by
      simpa using h0.pow 2
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le]
    have h2 := h1.eventually (Iio_mem_nhds (inv_pos.mpr (Real.exp_pos 1)))
    filter_upwards [h2, eventually_gt_atTop (Real.exp 1)] with x hx hx1
    have hlog_pos : 0 < Real.log x := by
      have : 1 < Real.log x := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx1
      linarith
    have hxpos : 0 < x := lt_trans (Real.exp_pos 1) hx1
    have hsq_pos : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlog_pos
    rw [lt_div_iff₀ hsq_pos]
    have hlt : (Real.log x) ^ 2 / x < (Real.exp 1)⁻¹ := hx
    have hmul : (Real.log x) ^ 2 < (Real.exp 1)⁻¹ * x := (div_lt_iff₀ hxpos).mp hlt
    calc Real.exp 1 * (Real.log x) ^ 2
        < Real.exp 1 * ((Real.exp 1)⁻¹ * x) := mul_lt_mul_of_pos_left hmul (Real.exp_pos 1)
      _ = x := by field_simp [(Real.exp_pos 1).ne']
  filter_upwards [htheta, hev_loglog, hev_invlog, hev_xlog2, eventually_gt_atTop (Real.exp 2)] with
      x hth hll hinv hxlog2 hx2
  have hxpos : 0 < x := lt_trans (Real.exp_pos 2) hx2
  have hlog_gt1 : 1 < Real.log x := by
    have : (2 : ℝ) < Real.log x := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) hx2
    linarith
  have hlog_pos : 0 < Real.log x := by linarith
  let y : ℝ := x / (Real.log x) ^ 2
  have hy_gt : Real.exp 1 < y := hxlog2
  have hy_pos : 0 < y := lt_trans (Real.exp_pos 1) hy_gt
  have hlogy_pos : 0 < Real.log y := by
    have : 1 < Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hy_gt
    linarith
  have hlogy_ge : (1 - u) * Real.log x ≤ Real.log y := by
    have hlog_eq : Real.log y = Real.log x - 2 * Real.log (Real.log x) := by
      dsimp only [y]
      rw [Real.log_div hxpos.ne' (sq_pos_of_pos hlog_pos).ne', Real.log_pow]
      ring
    linarith
  -- Split `primesLE ⌊x⌋₊` at `y` (keeping `p : ℕ`!)
  let P_lo : Finset ℕ := (primesLE ⌊x⌋₊).filter fun p : ℕ => (p : ℝ) ≤ y
  let P_hi : Finset ℕ := (primesLE ⌊x⌋₊).filter fun p : ℕ => ¬ ((p : ℝ) ≤ y)
  have hcard_split : ((primesLE ⌊x⌋₊).card : ℝ) = (P_lo.card : ℝ) + (P_hi.card : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not (primesLE ⌊x⌋₊) (fun p : ℕ => (p : ℝ) ≤ y)
      (fun _ => (1 : ℝ))
    simpa [P_lo, P_hi] using h.symm
  have hlo_le : (P_lo.card : ℝ) ≤ y := by
    have hsub : P_lo ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpy⟩
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
      exact Finset.mem_Icc.mpr ⟨hp_prime.one_le, Nat.le_floor hpy⟩
    have hc : P_lo.card ≤ ⌊y⌋₊ := by
      calc P_lo.card ≤ (Finset.Icc 1 ⌊y⌋₊).card := Finset.card_le_card hsub
        _ = ⌊y⌋₊ := by simp
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hy_pos.le)
  have hhi_le : (P_hi.card : ℝ) * Real.log y ≤ Chebyshev.theta x := by
    have htheta_eq : Chebyshev.theta x = ∑ p ∈ primesLE ⌊x⌋₊, Real.log (p : ℝ) := by
      unfold Chebyshev.theta
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [primesLE, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.2, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h2.pos, h1⟩, h2⟩⟩
    rw [htheta_eq]
    calc (P_hi.card : ℝ) * Real.log y
        = ∑ _p ∈ P_hi, Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_hi, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : y < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
          exact Real.log_le_log hy_pos hgt.le
      _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro p hp _
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
          exact Real.log_nonneg hp1
  have hhi_div : (P_hi.card : ℝ) ≤ ((1 + u) / (1 - u)) * (x / Real.log x) := by
    have h1 : (P_hi.card : ℝ) * ((1 - u) * Real.log x) ≤ (1 + u) * x := by
      calc (P_hi.card : ℝ) * ((1 - u) * Real.log x)
          ≤ (P_hi.card : ℝ) * Real.log y := mul_le_mul_of_nonneg_left hlogy_ge (Nat.cast_nonneg _)
        _ ≤ Chebyshev.theta x := hhi_le
        _ ≤ (1 + u) * x := hth
    have hden_pos : 0 < (1 - u) * Real.log x := mul_pos (by linarith) hlog_pos
    have h2 : (P_hi.card : ℝ) ≤ ((1 + u) * x) / ((1 - u) * Real.log x) :=
      (le_div_iff₀ hden_pos).mpr h1
    calc (P_hi.card : ℝ) ≤ ((1 + u) * x) / ((1 - u) * Real.log x) := h2
      _ = ((1 + u) / (1 - u)) * (x / Real.log x) := by
          field_simp [(by linarith : (1 : ℝ) - u ≠ 0), hlog_pos.ne']
  have hy_bound : y ≤ u * (x / Real.log x) := by
    have h1 : y = (1 / Real.log x) * (x / Real.log x) := by
      dsimp only [y]; field_simp [hlog_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right hinv (div_nonneg hxpos.le hlog_pos.le)
  have hcoeff : u + (1 + u) / (1 - u) ≤ 1 + δ := by
    have h1 : (1 + u) / (1 - u) ≤ 1 + 3 * u := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - u)]
      nlinarith
    linarith
  rw [hcard_split]
  calc (P_lo.card : ℝ) + (P_hi.card : ℝ)
      ≤ u * (x / Real.log x) + ((1 + u) / (1 - u)) * (x / Real.log x) :=
        add_le_add (hlo_le.trans hy_bound) hhi_div
    _ = (u + (1 + u) / (1 - u)) * (x / Real.log x) := by ring
    _ ≤ (1 + δ) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right hcoeff (div_nonneg hxpos.le hlog_pos.le)

/-- **Discrete Prime-Sum Lemma**: for every `δ > 0`, there exists `X₀ ≥ 4` such that for all `X ≥ X₀`,
`∑ p ∈ primesLE ⌊X⌋₊, (X - p) ≤ (1 + δ) * X^2 / (2 * log X)`. -/
lemma sum_primes_sub_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∑ p ∈ primesLE ⌊X⌋₊, (X - (p : ℝ)) ≤ (1 + δ) * X ^ 2 / (2 * Real.log X) := by
  let u : ℝ := min (δ / 8) (1 / 8)
  have hu_pos : 0 < u := lt_min (by linarith) (by norm_num)
  have hu_le : u ≤ 1 / 8 := min_le_right _ _
  have hu_d : u ≤ δ / 8 := min_le_left _ _
  let m : ℕ := max 1 ⌈1 / u⌉₊
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ u := by
    have h1 : 1 / u ≤ (m : ℝ) := (Nat.le_ceil (1 / u)).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hm_Rpos]
    have h2 : 1 ≤ u * (m : ℝ) := by
      have := (div_le_iff₀ hu_pos).mp h1
      linarith
    linarith
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (primeCounting_upper_pnt hu_pos)
  let X₀ : ℝ := max 4 (max ((m : ℝ) * max X₁ 4) (Real.exp (Real.log (m : ℝ) / u)))
  have hX₀_4 : 4 ≤ X₀ := le_max_left _ _
  refine ⟨X₀, hX₀_4, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := hX₀_4.trans hX
  have hXpos : 0 < X := by linarith
  have hXm : (m : ℝ) * max X₁ 4 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXexp : Real.exp (Real.log (m : ℝ) / u) ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogm_le : Real.log (m : ℝ) ≤ u * Real.log X := by
    have h1 : Real.log (m : ℝ) / u ≤ Real.log X := by
      rw [← Real.log_exp (Real.log (m : ℝ) / u)]
      exact Real.log_le_log (Real.exp_pos _) hXexp
    linarith [(div_le_iff₀ hu_pos).mp h1]
  let step : ℝ := X / (m : ℝ)
  have hstep_pos : 0 < step := div_pos hXpos hm_Rpos
  -- Step 1: Pointwise step-function domination
  have hpt : ∀ p ∈ primesLE ⌊X⌋₊,
      X - (p : ℝ) ≤ ∑ j ∈ Finset.range m,
        (if (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * step then step else 0) := by
    intro p hp
    have hp_leX : (p : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans
      (Nat.floor_le hXpos.le)
    let q : ℕ := ⌊(p : ℝ) / step⌋₊
    have hq_le : q * step ≤ (p : ℝ) := by
      have := Nat.floor_le (div_nonneg (Nat.cast_nonneg p) hstep_pos.le)
      exact (le_div_iff₀ hstep_pos).mp this
    have hlt_succ : ∀ j ∈ Finset.range m, q ≤ j → (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * step := by
      intro j _ hqj
      have h1 : (p : ℝ) / step < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (q : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hqj
      have h3 : (p : ℝ) / step ≤ ((j + 1 : ℕ) : ℝ) := le_trans h1.le h2
      exact (div_le_iff₀ hstep_pos).mp h3
    by_cases hqm : q ≤ m
    · have hsub : Finset.Ico q m ⊆ Finset.range m := fun j hj =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      have hsum_ge : ((m - q : ℕ) : ℝ) * step ≤
          ∑ j ∈ Finset.range m, (if (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * step then step else 0) := by
        calc ((m - q : ℕ) : ℝ) * step
            = ∑ _j ∈ Finset.Ico q m, step := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ = ∑ j ∈ Finset.Ico q m, (if (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * step then step else 0) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [ite_eq_left (hlt_succ j (hsub hj) (Finset.mem_Ico.mp hj).1)]
          _ ≤ ∑ j ∈ Finset.range m, (if (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * step then step else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_
                split_ifs <;> linarith
      have hmstep : (m : ℝ) * step = X := by dsimp only [step]; field_simp [hm_Rpos.ne']
      have hsub_cast : ((m - q : ℕ) : ℝ) = (m : ℝ) - (q : ℝ) := Nat.cast_sub hqm
      rw [hsub_cast, sub_mul, hmstep] at hsum_ge
      linarith
    · have hmq : (m : ℝ) < (q : ℝ) := by exact_mod_cast not_le.mp hqm
      have hmstep : (m : ℝ) * step = X := by dsimp only [step]; field_simp [hm_Rpos.ne']
      have : X < (p : ℝ) := by
        calc X = (m : ℝ) * step := hmstep.symm
          _ < (q : ℝ) * step := mul_lt_mul_of_pos_right hmq hstep_pos
          _ ≤ (p : ℝ) := hq_le
      linarith
  -- Step 2: Swap sums and apply `primeCounting_upper_pnt` at each `x_j = (j+1) * step`
  have hswap : ∑ p ∈ primesLE ⌊X⌋₊, (X - (p : ℝ)) ≤
      step * ∑ j ∈ Finset.range m, ((primesLE ⌊((j + 1 : ℕ) : ℝ) * step⌋₊).card : ℝ) := by
    calc ∑ p ∈ primesLE ⌊X⌋₊, (X - (p : ℝ))
        ≤ ∑ p ∈ primesLE ⌊X⌋₊, ∑ j ∈ Finset.range m,
            (if (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * step then step else 0) := Finset.sum_le_sum hpt
      _ = ∑ j ∈ Finset.range m, ∑ p ∈ primesLE ⌊X⌋₊,
            (if (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * step then step else 0) := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range m, step * ((primesLE ⌊((j + 1 : ℕ) : ℝ) * step⌋₊).card : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hstep_pos.le
          exact_mod_cast Finset.card_le_card (fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpP, hple⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hple),
              (Finset.mem_filter.mp hpP).2⟩)
      _ = step * ∑ j ∈ Finset.range m, ((primesLE ⌊((j + 1 : ℕ) : ℝ) * step⌋₊).card : ℝ) := by
          rw [Finset.mul_sum]
  -- Step 3: Bound each `π((j+1) * step)`
  have hterm : ∀ j ∈ Finset.range m,
      ((primesLE ⌊((j + 1 : ℕ) : ℝ) * step⌋₊).card : ℝ) ≤
        ((1 + u) / (1 - u)) * (((j + 1 : ℕ) : ℝ) * step / Real.log X) := by
    intro j _
    let xj : ℝ := ((j + 1 : ℕ) : ℝ) * step
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hstep_ge : max X₁ 4 ≤ step := (le_div_iff₀ hm_Rpos).mpr (by linarith)
    have hxj_ge_step : step ≤ xj := by
      calc step = 1 * step := (one_mul _).symm
        _ ≤ ((j + 1 : ℕ) : ℝ) * step := mul_le_mul_of_nonneg_right hj1 hstep_pos.le
    have hxj_X₁ : X₁ ≤ xj := (le_max_left _ _).trans (hstep_ge.trans hxj_ge_step)
    have hxj_4 : 4 ≤ xj := (le_max_right _ _).trans (hstep_ge.trans hxj_ge_step)
    have hlogxj_pos : 0 < Real.log xj := Real.log_pos (by linarith)
    have hlogxj_ge : (1 - u) * Real.log X ≤ Real.log xj := by
      have h1 : Real.log step ≤ Real.log xj := Real.log_le_log hstep_pos hxj_ge_step
      have h2 : Real.log step = Real.log X - Real.log (m : ℝ) :=
        Real.log_div hXpos.ne' hm_Rpos.ne'
      linarith
    have hpnt := hX₁ xj hxj_X₁
    have hden_pos : 0 < (1 - u) * Real.log X := mul_pos (by linarith) hlogX_pos
    calc ((primesLE ⌊xj⌋₊).card : ℝ)
        ≤ (1 + u) * (xj / Real.log xj) := hpnt
      _ ≤ (1 + u) * (xj / ((1 - u) * Real.log X)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact div_le_div_of_nonneg_left (by linarith) hden_pos hlogxj_ge
      _ = ((1 + u) / (1 - u)) * (xj / Real.log X) := by
          field_simp [(by linarith : (1 : ℝ) - u ≠ 0), hlogX_pos.ne']
  -- Step 4: Sum `j + 1` over `j ∈ range m` = `m * (m + 1) / 2`
  have hsum_j : ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hR : (2 : ℝ) * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  have hfinal_coeff : ((1 + u) / (1 - u)) * (1 + 1 / (m : ℝ)) ≤ 1 + δ := by
    have h1 : (1 + u) / (1 - u) ≤ 1 + 3 * u := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - u)]
      nlinarith
    have h2 : 1 + 1 / (m : ℝ) ≤ 1 + u := by linarith
    calc ((1 + u) / (1 - u)) * (1 + 1 / (m : ℝ))
        ≤ (1 + 3 * u) * (1 + u) := mul_le_mul h1 h2 (by positivity) (by linarith)
      _ ≤ 1 + 8 * u := by nlinarith
      _ ≤ 1 + δ := by linarith
  calc ∑ p ∈ primesLE ⌊X⌋₊, (X - (p : ℝ))
      ≤ step * ∑ j ∈ Finset.range m, ((primesLE ⌊((j + 1 : ℕ) : ℝ) * step⌋₊).card : ℝ) := hswap
    _ ≤ step * ∑ j ∈ Finset.range m, (((1 + u) / (1 - u)) * (((j + 1 : ℕ) : ℝ) * step / Real.log X)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hstep_pos.le
    _ = ((1 + u) / (1 - u)) * (step ^ 2 / Real.log X) * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) := by
        have hpull : ∑ j ∈ Finset.range m, ((1 + u) / (1 - u)) * (((j + 1 : ℕ) : ℝ) * step / Real.log X) =
            ((1 + u) / (1 - u)) * (step / Real.log X) * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull]; ring
    _ = ((1 + u) / (1 - u)) * (1 + 1 / (m : ℝ)) * (X ^ 2 / (2 * Real.log X)) := by
        rw [hsum_j]
        dsimp only [step]
        field_simp [hm_Rpos.ne', hlogX_pos.ne']
    _ ≤ (1 + δ) * (X ^ 2 / (2 * Real.log X)) :=
        mul_le_mul_of_nonneg_right hfinal_coeff (div_nonneg (sq_nonneg X) (by linarith))
    _ = (1 + δ) * X ^ 2 / (2 * Real.log X) := by ring

/-- Step weight `c_t = log ((t + 2) / (t + 1))`. -/
noncomputable def tauTerm (t : ℕ) : ℝ :=
  Real.log (((t : ℝ) + 2) / ((t : ℝ) + 1))

lemma tauTerm_pos (t : ℕ) : 0 < tauTerm t := by
  unfold tauTerm
  refine Real.log_pos ?_
  rw [one_lt_div (by positivity)]
  linarith

lemma tauTerm_le_inv (t : ℕ) : tauTerm t ≤ 1 / ((t : ℝ) + 1) := by
  unfold tauTerm
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (t : ℝ) + 2)
    (by positivity : (0 : ℝ) < (t : ℝ) + 1))
  have h2 : ((t : ℝ) + 2) / ((t : ℝ) + 1) - 1 = 1 / ((t : ℝ) + 1) := by
    field_simp [(by positivity : (0 : ℝ) < (t : ℝ) + 1).ne']; ring
  linarith

lemma sum_tauTerm_eq_log (e : ℕ) :
    ∑ t ∈ Finset.range e, tauTerm t = Real.log ((e : ℝ) + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    unfold tauTerm
    have h1 : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (e : ℝ) + 2 := by positivity
    rw [← Real.log_mul h1.ne' (div_pos h2 h1).ne']
    congr 1
    push_cast
    field_simp [h1.ne']
    ring

lemma bbmstTau_summable : Summable (fun t : ℕ => tauTerm t ^ 2) := by
  have hinv : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have hshift := (summable_nat_add_iff 1).mpr h
    simpa [one_div] using hshift
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) (fun t => ?_) hinv
  have h1 := tauTerm_le_inv t
  have h2 := (tauTerm_pos t).le
  have hsq := mul_le_mul h1 h1 h2 (by positivity)
  simpa [sq, one_div] using hsq

lemma bbmstTau_pos : 0 < Erdos1189.bbmstTau := by
  have h0 : 0 < tauTerm 0 ^ 2 := sq_pos_of_pos (tauTerm_pos 0)
  have hle : tauTerm 0 ^ 2 ≤ Erdos1189.bbmstTau :=
    bbmstTau_summable.le_tsum 0 (fun t _ => sq_nonneg _)
  linarith

lemma sum_tauTerm_sq_le_bbmstTau (S : Finset ℕ) :
    ∑ t ∈ S, tauTerm t ^ 2 ≤ Erdos1189.bbmstTau :=
  bbmstTau_summable.sum_le_tsum S (fun _ _ => sq_nonneg _)

/-- Tail bound: for `1 ≤ t₀`, `∑ t ∈ Ico t₀ E, (tauTerm t)^2 ≤ 1 / t₀`. -/
lemma sum_tauTerm_sq_Ico_le {t₀ E : ℕ} (ht₀ : 1 ≤ t₀) :
    ∑ t ∈ Finset.Ico t₀ E, tauTerm t ^ 2 ≤ 1 / (t₀ : ℝ) := by
  have htele : ∀ n : ℕ, ∑ t ∈ Finset.Ico t₀ (t₀ + n), (1 / (t : ℝ) - 1 / ((t : ℝ) + 1)) =
      1 / (t₀ : ℝ) - 1 / ((t₀ + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show t₀ + (n + 1) = (t₀ + n) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : t₀ ≤ t₀ + n), ih]
      push_cast
      ring
  by_cases hle : t₀ ≤ E
  · calc ∑ t ∈ Finset.Ico t₀ E, tauTerm t ^ 2
        ≤ ∑ t ∈ Finset.Ico t₀ E, (1 / (t : ℝ) - 1 / ((t : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := ht₀.trans (Finset.mem_Ico.mp ht).1
          have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
          have ht1pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
          have h1 := tauTerm_le_inv t
          have hsq : tauTerm t ^ 2 ≤ 1 / ((t : ℝ) + 1) ^ 2 := by
            have := mul_le_mul h1 h1 (tauTerm_pos t).le (by positivity)
            simpa [sq, one_div] using this
          have h2 : 1 / ((t : ℝ) + 1) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t : ℝ) + 1) := by
            have heq : 1 / (t : ℝ) - 1 / ((t : ℝ) + 1) = 1 / ((t : ℝ) * ((t : ℝ) + 1)) := by
              field_simp [htpos.ne', ht1pos.ne']; ring
            rw [heq]
            refine one_div_le_one_div_of_le (mul_pos htpos ht1pos) ?_
            nlinarith
          exact hsq.trans h2
      _ = 1 / (t₀ : ℝ) - 1 / (E : ℝ) := by
          have := htele (E - t₀)
          rw [Nat.add_sub_of_le hle] at this
          exact this
      _ ≤ 1 / (t₀ : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (E : ℝ) := by positivity
          linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- **Master Lagrange Divisor Identity**: for any finite set `P : Finset ℕ`, exponent function `e`,
`E ≥ sup_{p ∈ P} e p`, and `lam > 0`:
`log (∏ p ∈ P, (e p + 1)) ≤ lam * (∑ p ∈ P, e p * (p - 1)) + ∑ t ∈ range E, lam * ∑ p ∈ P with p ≤ c_t/lam + 1, (c_t/lam + 1 - p)`. -/
lemma master_lagrange_bound (P : Finset ℕ) (e : ℕ → ℕ) (E : ℕ)
    (hE : ∀ p ∈ P, e p ≤ E) {lam : ℝ} (hlam : 0 < lam) :
    Real.log (∏ p ∈ P, ((e p : ℝ) + 1)) ≤
      lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) +
      ∑ t ∈ Finset.range E,
        lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
          (tauTerm t / lam + 1 - (p : ℝ)) := by
  have hlog_prod : Real.log (∏ p ∈ P, ((e p : ℝ) + 1)) =
      ∑ p ∈ P, ∑ t ∈ Finset.range (e p), tauTerm t := by
    rw [Real.log_prod (fun p _ => by positivity)]
    refine Finset.sum_congr rfl fun p _ => (sum_tauTerm_eq_log (e p)).symm
  have hlin : lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) =
      ∑ p ∈ P, ∑ _t ∈ Finset.range (e p), lam * ((p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hdiff : Real.log (∏ p ∈ P, ((e p : ℝ) + 1)) - lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) =
      ∑ p ∈ P, ∑ t ∈ Finset.range (e p), (tauTerm t - lam * ((p : ℝ) - 1)) := by
    rw [hlog_prod, hlin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_sub_distrib]
  have hstep1 : ∑ p ∈ P, ∑ t ∈ Finset.range (e p), (tauTerm t - lam * ((p : ℝ) - 1)) ≤
      ∑ t ∈ Finset.range E, ∑ p ∈ P, max 0 (tauTerm t - lam * ((p : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp => ?_
    calc ∑ t ∈ Finset.range (e p), (tauTerm t - lam * ((p : ℝ) - 1))
        ≤ ∑ t ∈ Finset.range (e p), max 0 (tauTerm t - lam * ((p : ℝ) - 1)) :=
          Finset.sum_le_sum fun t _ => le_max_right _ _
      _ ≤ ∑ t ∈ Finset.range E, max 0 (tauTerm t - lam * ((p : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hE p hp))
            (fun _ _ _ => le_max_left _ _)
  have hstep2 : ∀ t ∈ Finset.range E,
      ∑ p ∈ P, max 0 (tauTerm t - lam * ((p : ℝ) - 1)) =
        lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
          (tauTerm t / lam + 1 - (p : ℝ)) := by
    intro t _
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1)]
    have hzero : ∑ p ∈ P.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ tauTerm t / lam + 1)),
        max 0 (tauTerm t - lam * ((p : ℝ) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hgt : tauTerm t / lam + 1 < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hneg : tauTerm t - lam * ((p : ℝ) - 1) ≤ 0 := by
        have h1 : tauTerm t < lam * ((p : ℝ) - 1) := by
          have := mul_lt_mul_of_pos_left (by linarith : tauTerm t / lam < (p : ℝ) - 1) hlam
          rwa [mul_div_cancel₀ _ hlam.ne'] at this
        linarith
      exact max_eq_left hneg
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hle : (p : ℝ) ≤ tauTerm t / lam + 1 := (Finset.mem_filter.mp hp).2
    have hnonneg : 0 ≤ tauTerm t - lam * ((p : ℝ) - 1) := by
      have h1 : lam * ((p : ℝ) - 1) ≤ tauTerm t := by
        have := mul_le_mul_of_nonneg_left (by linarith : (p : ℝ) - 1 ≤ tauTerm t / lam) hlam.le
        rwa [mul_div_cancel₀ _ hlam.ne'] at this
      linarith
    rw [max_eq_right hnonneg]
    field_simp [hlam.ne']
    ring
  have hcomb : Real.log (∏ p ∈ P, ((e p : ℝ) + 1)) - lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ t ∈ Finset.range E,
        lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
          (tauTerm t / lam + 1 - (p : ℝ)) := by
    rw [hdiff]
    calc ∑ p ∈ P, ∑ t ∈ Finset.range (e p), (tauTerm t - lam * ((p : ℝ) - 1))
        ≤ ∑ t ∈ Finset.range E, ∑ p ∈ P, max 0 (tauTerm t - lam * ((p : ℝ) - 1)) := hstep1
      _ = ∑ t ∈ Finset.range E, lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
            (tauTerm t / lam + 1 - (p : ℝ)) := Finset.sum_congr rfl hstep2
  linarith

/-- **Big-Prime Divisor Bound**: If `M_cut ≥ X₀` (where `X₀ ≥ 4` witnesses `sum_primes_sub_le δ`),
then for any `N > 0`, `W ⊆ bigCoords N M_cut` with weight `≤ x`:
`(dBig N M_cut W : ℝ) ≤ exp (√(2 * (1 + δ) * (M_cut / (M_cut - 1))^2 * bbmstTau * (x + 1) / log M_cut))`. -/
lemma dBig_le_exp {δ X₀ : ℝ} (hδ : 0 < δ) (hX₀4 : 4 ≤ X₀)
    (hsum_p : ∀ X : ℝ, X₀ ≤ X →
      ∑ p ∈ primesLE ⌊X⌋₊, (X - (p : ℝ)) ≤ (1 + δ) * X ^ 2 / (2 * Real.log X))
    {N M_cut x : ℕ} (hM_ge : X₀ ≤ (M_cut : ℝ))
    (W : Finset (CoordIdx N))
    (hwt : ∑ p ∈ N.primeFactors.filter (M_cut ≤ ·), coordMult N W p * (p - 1) ≤ x) :
    (dBig N M_cut W : ℝ) ≤
      Real.exp (Real.sqrt (2 * (1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
        Erdos1189.bbmstTau * ((x : ℝ) + 1) / Real.log (M_cut : ℝ))) := by
  let P : Finset ℕ := N.primeFactors.filter (M_cut ≤ ·)
  let e : ℕ → ℕ := coordMult N W
  have hM4 : (4 : ℝ) ≤ (M_cut : ℝ) := hX₀4.trans hM_ge
  have hM1_pos : (0 : ℝ) < (M_cut : ℝ) - 1 := by linarith
  have hlogM_pos : 0 < Real.log (M_cut : ℝ) := Real.log_pos (by linarith)
  let A : ℝ := (1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 * Erdos1189.bbmstTau
  have hA_pos : 0 < A := by
    refine mul_pos (mul_pos (by linarith) (sq_pos_of_pos (div_pos (by linarith) hM1_pos))) bbmstTau_pos
  let y : ℝ := (x : ℝ) + 1
  have hy_pos : 0 < y := by positivity
  let lam : ℝ := Real.sqrt (A / (2 * y * Real.log (M_cut : ℝ)))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hA_pos (by positivity))
  have hdBig_pos : (0 : ℝ) < (dBig N M_cut W : ℝ) := by
    unfold dBig
    push_cast
    exact Finset.prod_pos fun p _ => by positivity
  rw [← Real.log_le_iff_le_exp hdBig_pos]
  have hdBig_eq : (dBig N M_cut W : ℝ) = ∏ p ∈ P, ((e p : ℝ) + 1) := by
    unfold dBig; push_cast; rfl
  rw [hdBig_eq]
  let E : ℕ := P.sup e
  have hE : ∀ p ∈ P, e p ≤ E := fun p hp => Finset.le_sup hp
  have hml := master_lagrange_bound P e E hE hlam_pos
  -- Bound the linear term `lam * ∑ p ∈ P, e p * (p - 1) ≤ lam * y`
  have hwt_R : ∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1) ≤ y := by
    have h1 : ∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1) =
        ((∑ p ∈ P, e p * (p - 1) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [h1]
    have h2 : ((∑ p ∈ P, e p * (p - 1) : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hwt
    linarith
  -- Bound each `t`-slice using `hsum_p`!
  have hslice : ∀ t ∈ Finset.range E,
      lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
        (tauTerm t / lam + 1 - (p : ℝ)) ≤
        ((1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (2 * lam * Real.log (M_cut : ℝ))) *
          tauTerm t ^ 2 := by
    intro t _
    let Xt : ℝ := tauTerm t / lam + 1
    let Pt : Finset ℕ := P.filter fun p : ℕ => (p : ℝ) ≤ Xt
    change lam * ∑ p ∈ Pt, (Xt - (p : ℝ)) ≤ _
    by_cases hne : Pt.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      rcases Finset.mem_filter.mp hp0 with ⟨hp0P, hp0le⟩
      have hp0M : (M_cut : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp0P).2
      have hXt_geM : (M_cut : ℝ) ≤ Xt := hp0M.trans hp0le
      have hXt_geX₀ : X₀ ≤ Xt := hM_ge.trans hXt_geM
      have hXt_pos : 0 < Xt := by linarith
      have hsub : Pt ⊆ primesLE ⌊Xt⌋₊ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hple⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hple),
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1⟩
      have hsum_le : ∑ p ∈ Pt, (Xt - (p : ℝ)) ≤ (1 + δ) * Xt ^ 2 / (2 * Real.log Xt) := by
        calc ∑ p ∈ Pt, (Xt - (p : ℝ))
            ≤ ∑ p ∈ primesLE ⌊Xt⌋₊, (Xt - (p : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
              have hpX : (p : ℝ) ≤ Xt :=
                (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans
                  (Nat.floor_le hXt_pos.le)
              linarith
          _ ≤ (1 + δ) * Xt ^ 2 / (2 * Real.log Xt) := hsum_p Xt hXt_geX₀
      have hXt_le_ct : Xt ≤ ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) * (tauTerm t / lam) := by
        have h1 : (M_cut : ℝ) * (Xt - 1) ≥ ((M_cut : ℝ) - 1) * Xt := by nlinarith
        have h2 : Xt - 1 = tauTerm t / lam := by dsimp only [Xt]; ring
        rw [h2] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hM1_pos]
        linarith
      have hXt_sq : Xt ^ 2 ≤ ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 * (tauTerm t / lam) ^ 2 := by
        calc Xt ^ 2 ≤ (((M_cut : ℝ) / ((M_cut : ℝ) - 1)) * (tauTerm t / lam)) ^ 2 :=
              pow_le_pow_left₀ hXt_pos.le hXt_le_ct 2
          _ = ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 * (tauTerm t / lam) ^ 2 := mul_pow _ _ 2
      have hlogXt_ge : Real.log (M_cut : ℝ) ≤ Real.log Xt :=
        Real.log_le_log (by linarith) hXt_geM
      calc lam * ∑ p ∈ Pt, (Xt - (p : ℝ))
          ≤ lam * ((1 + δ) * Xt ^ 2 / (2 * Real.log Xt)) :=
            mul_le_mul_of_nonneg_left hsum_le hlam_pos.le
        _ ≤ lam * ((1 + δ) * Xt ^ 2 / (2 * Real.log (M_cut : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ ≤ lam * ((1 + δ) * (((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 * (tauTerm t / lam) ^ 2) /
              (2 * Real.log (M_cut : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXt_sq (by linarith)) (by positivity)
        _ = ((1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (2 * lam * Real.log (M_cut : ℝ))) *
              tauTerm t ^ 2 := by
            field_simp [hlam_pos.ne', hlogM_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
      positivity
  have hsum_slices : ∑ t ∈ Finset.range E,
      lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
        (tauTerm t / lam + 1 - (p : ℝ)) ≤ A / (2 * lam * Real.log (M_cut : ℝ)) := by
    calc ∑ t ∈ Finset.range E,
          lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
            (tauTerm t / lam + 1 - (p : ℝ))
        ≤ ∑ t ∈ Finset.range E,
            ((1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (2 * lam * Real.log (M_cut : ℝ))) *
              tauTerm t ^ 2 := Finset.sum_le_sum hslice
      _ = ((1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (2 * lam * Real.log (M_cut : ℝ))) *
            ∑ t ∈ Finset.range E, tauTerm t ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ((1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (2 * lam * Real.log (M_cut : ℝ))) *
            Erdos1189.bbmstTau :=
          mul_le_mul_of_nonneg_left (sum_tauTerm_sq_le_bbmstTau _) (by positivity)
      _ = A / (2 * lam * Real.log (M_cut : ℝ)) := by dsimp only [A]; ring
  have hopt : lam * y + A / (2 * lam * Real.log (M_cut : ℝ)) =
      Real.sqrt (2 * A * y / Real.log (M_cut : ℝ)) := by
    have hlam_sq : lam ^ 2 = A / (2 * y * Real.log (M_cut : ℝ)) :=
      Real.sq_sqrt (div_nonneg hA_pos.le (by positivity))
    have hterm2 : A / (2 * lam * Real.log (M_cut : ℝ)) = lam * y := by
      have hA_eq : A = lam ^ 2 * (2 * y * Real.log (M_cut : ℝ)) := by
        rw [hlam_sq]; field_simp [hy_pos.ne', hlogM_pos.ne']
      rw [hA_eq]; field_simp [hlam_pos.ne', hlogM_pos.ne']
    rw [hterm2, ← two_mul, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (lam * y))]
    congr 1
    calc (2 * (lam * y)) ^ 2 = 4 * lam ^ 2 * y ^ 2 := by ring
      _ = 4 * (A / (2 * y * Real.log (M_cut : ℝ))) * y ^ 2 := by rw [hlam_sq]
      _ = 2 * A * y / Real.log (M_cut : ℝ) := by field_simp [hy_pos.ne', hlogM_pos.ne']; ring
  have hA_expand : 2 * A * y / Real.log (M_cut : ℝ) =
      2 * (1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
        Erdos1189.bbmstTau * ((x : ℝ) + 1) / Real.log (M_cut : ℝ) := by
    dsimp only [A, y]; ring
  calc Real.log (∏ p ∈ P, ((e p : ℝ) + 1))
      ≤ lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) +
        ∑ t ∈ Finset.range E,
          lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
            (tauTerm t / lam + 1 - (p : ℝ)) := hml
    _ ≤ lam * y + A / (2 * lam * Real.log (M_cut : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hwt_R hlam_pos.le) hsum_slices
    _ = Real.sqrt (2 * A * y / Real.log (M_cut : ℝ)) := hopt
    _ = Real.sqrt (2 * (1 + δ) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
          Erdos1189.bbmstTau * ((x : ℝ) + 1) / Real.log (M_cut : ℝ)) := by rw [hA_expand]

/-- Helper for `dSmall_le_exp`: large-`k` asymptotic setup. -/
lemma dSmall_hev1 {η X₁ X₀ : ℝ} (hη0 : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp 4 ≤ (k : ℝ) ∧
      max X₁ 4 ≤ (⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊ : ℝ) ∧
      Real.log (k : ℝ) / 4 ≤ Real.log (⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊ : ℝ) ∧
      X₀ ≤ Real.sqrt (Real.sqrt (Real.sqrt (k : ℝ))) ∧
      Real.sqrt (Real.sqrt (k : ℝ)) ≤ η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
  have hsqrt_inf : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) atTop atTop :=
    Tendsto.comp Real.tendsto_sqrt_atTop
      (Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hM_inf : Tendsto (fun k : ℕ => (⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊ : ℝ))
      atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop (pow_pos hη0 3) hsqrt_inf))
  have h1 : ∀ᶠ k : ℕ in atTop, Real.exp 4 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have h2 : ∀ᶠ k : ℕ in atTop,
      max X₁ 4 ≤ (⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊ : ℝ) :=
    hM_inf.eventually (eventually_ge_atTop _)
  have h3 : ∀ᶠ k : ℕ in atTop,
      Real.log (k : ℝ) / 4 ≤ Real.log (⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊ : ℝ) := by
    have hlim : Tendsto (fun k : ℕ => Real.sqrt (Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      dsimp only [Function.comp_apply]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hpos2 : 0 < Real.sqrt (Real.sqrt (k : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hkpos)
      have hpos1 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
      field_simp [hpos2.ne', hpos1.ne']
      exact (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    have hcmp : ∀ᶠ k : ℕ in atTop,
        Real.sqrt (Real.sqrt (k : ℝ)) + 1 ≤ η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
      have hsqk_inf : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η ^ 3 / 2)),
          hsqk_inf.eventually (eventually_ge_atTop (2 / η ^ 3)),
          tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))] with k hlt hbig hexp
      have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hexp
      have hlog1 : 1 ≤ Real.log (k : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
      have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
      have ha : Real.sqrt (Real.sqrt (k : ℝ)) < (η ^ 3 / 2) * Real.sqrt (k : ℝ) :=
        (div_lt_iff₀ hsq_pos).mp hlt
      have hb : 1 ≤ (η ^ 3 / 2) * Real.sqrt (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ η ^ 3 / 2)
        have hsimp : (η ^ 3 / 2) * (2 / η ^ 3) = 1 := by field_simp [(pow_pos hη0 3).ne']
        linarith
      have hprod : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [pow_pos hη0 3]
    filter_upwards [hcmp, h1] with k hkcmp hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hk1
    have hss_pos : 0 < Real.sqrt (Real.sqrt (k : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hkpos)
    have hfloor_ge : Real.sqrt (Real.sqrt (k : ℝ)) ≤
        (⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)))
      linarith
    have hlog_ss : Real.log (Real.sqrt (Real.sqrt (k : ℝ))) = Real.log (k : ℝ) / 4 := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hkpos.le]; ring
    rw [← hlog_ss]
    exact Real.log_le_log hss_pos hfloor_ge
  have h4 : ∀ᶠ k : ℕ in atTop, X₀ ≤ Real.sqrt (Real.sqrt (Real.sqrt (k : ℝ))) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).eventually (eventually_ge_atTop X₀)
  have h5 : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (Real.sqrt (k : ℝ)) ≤ η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    have hlim : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.sqrt_eq_rpow]
    filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually
        (Iio_mem_nhds (sq_pos_of_pos hη0)), h1] with k hk hk1
    dsimp only [Function.comp_apply] at hk
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hk1
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by
      have : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith)
    have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
    have hlog_lt : Real.log (k : ℝ) ≤ η ^ 2 * Real.sqrt (k : ℝ) :=
      ((div_lt_iff₀ hsq_pos).mp hk).le
    have hsq_le : Real.sqrt (k : ℝ) ≤ η ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
      have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
      have := mul_le_mul_of_nonneg_left hlog_lt hsq_pos.le
      nlinarith
    calc Real.sqrt (Real.sqrt (k : ℝ))
        ≤ Real.sqrt (η ^ 2 * ((k : ℝ) / Real.log (k : ℝ))) := Real.sqrt_le_sqrt hsq_le
      _ = η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0.le]
  filter_upwards [h1, h2, h3, h4, h5] with k h1k h2k h3k h4k h5k
  exact ⟨h1k, h2k, h3k, h4k, h5k⟩

/-- **Small-Prime Divisor Bound**: For fixed `η ∈ (0, 1/10]` and sufficiently large `k`
with `M_cut = ⌊η^3 * √(k * log k)⌋₊`, every Simpson-valid `N > 0` satisfies
`(dSmall N M_cut : ℝ) ≤ exp (50 * η * √(k / log k))`. -/
lemma dSmall_le_exp {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∀ᶠ k : ℕ in atTop,
      let M_cut := ⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊
      ∀ N : ℕ, 0 < N → 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k →
        (dSmall N M_cut : ℝ) ≤ Real.exp (50 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) := by
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (primeCounting_upper_pnt (δ := 1) one_pos)
  obtain ⟨X₀, hX₀4, hsum_p⟩ := sum_primes_sub_le (δ := 1) one_pos
  let t₀ : ℕ := max 1 ⌈1 / η ^ 2⌉₊
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have ht₀_Rpos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀_ge1
  have h1t₀_le : 1 / (t₀ : ℝ) ≤ η ^ 2 := by
    have h1 : 1 / η ^ 2 ≤ (t₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ ht₀_Rpos]
    have := (div_le_iff₀ (sq_pos_of_pos hη0)).mp h1
    linarith
  have ht₀_le : (t₀ : ℝ) ≤ 2 / η ^ 2 := by
    have h1 : (⌈1 / η ^ 2⌉₊ : ℝ) < 1 / η ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / η ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hη0)]; nlinarith
    have h3 : (t₀ : ℝ) ≤ max 1 (1 / η ^ 2 + 1) := by
      dsimp only [t₀]
      push_cast
      exact max_le (le_max_left _ _) (le_trans h1.le (le_max_right _ _))
    have h4 : max (1 : ℝ) (1 / η ^ 2 + 1) = 1 / η ^ 2 + 1 := max_eq_right (by linarith)
    have h5 : 1 / η ^ 2 + 1 ≤ 2 / η ^ 2 := by
      rw [show (2 : ℝ) / η ^ 2 = 1 / η ^ 2 + 1 / η ^ 2 by ring]; linarith
    linarith
  filter_upwards [dSmall_hev1 (X₁ := X₁) (X₀ := X₀) hη0] with k ⟨hk_exp, hM_ge, hlogM_ge, hX₀_le, hq_le⟩
  intro M_cut N hN hsimp
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hk_exp
  have hlogk_ge4 : 4 ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hk_exp
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hM_le_R : (M_cut : ℝ) ≤ η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hM_ge4 : (4 : ℝ) ≤ (M_cut : ℝ) := (le_max_right _ _).trans hM_ge
  have hM_geX₁ : X₁ ≤ (M_cut : ℝ) := (le_max_left _ _).trans hM_ge
  let P : Finset ℕ := N.primeFactors.filter (· < M_cut)
  let e : ℕ → ℕ := fun p => N.factorization p
  let lam : ℝ := η / Real.sqrt ((k : ℝ) * Real.log (k : ℝ))
  have hlam_pos : 0 < lam := div_pos hη0 (Real.sqrt_pos.mpr (mul_pos hkpos hlogk_pos))
  have hdSmall_pos : (0 : ℝ) < (dSmall N M_cut : ℝ) := by
    unfold dSmall; push_cast; exact Finset.prod_pos fun _ _ => by positivity
  rw [← Real.log_le_iff_le_exp hdSmall_pos]
  have hdSmall_eq : (dSmall N M_cut : ℝ) = ∏ p ∈ P, ((e p : ℝ) + 1) := by
    unfold dSmall; push_cast; rfl
  rw [hdSmall_eq]
  let E : ℕ := max t₀ (P.sup e)
  have hE : ∀ p ∈ P, e p ≤ E := fun p hp => (Finset.le_sup hp).trans (le_max_right _ _)
  have hml := master_lagrange_bound P e E hE hlam_pos
  -- Linear term: `lam * ∑ p ∈ P, e p * (p - 1) ≤ lam * k = η * √(k / log k)`
  have hwt_k : ∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1) ≤ (k : ℝ) := by
    have h1 : ∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1) =
        ((∑ p ∈ P, e p * (p - 1) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [h1]
    have h2 : ∑ p ∈ P, e p * (p - 1) ≤ k := by
      calc ∑ p ∈ P, e p * (p - 1)
          ≤ ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ k := by omega
    exact_mod_cast h2
  have hlin_bound : lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) ≤
      η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    calc lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1))
        ≤ lam * (k : ℝ) := mul_le_mul_of_nonneg_left hwt_k hlam_pos.le
      _ = η * ((k : ℝ) / Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) := by dsimp only [lam]; ring
      _ = η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
          rw [div_sqrt_mul_eq_sqrt_div hkpos hlogk_pos]
  have hsplit_E : Finset.range E = Finset.range t₀ ∪ Finset.Ico t₀ E := by
    ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have : t₀ ≤ E := le_max_left _ _; omega
  have hdisj_E : Disjoint (Finset.range t₀) (Finset.Ico t₀ E) := by
    rw [Finset.disjoint_left]
    intro t h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  let sliceTerm (t : ℕ) : ℝ :=
    lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
      (tauTerm t / lam + 1 - (p : ℝ))
  -- Part 1: `t < t₀`!
  have hpart1 : ∑ t ∈ Finset.range t₀, sliceTerm t ≤
      16 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    have hcardP : (P.card : ℝ) ≤ 8 * η ^ 3 * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
      have hsubP : P ⊆ primesLE ⌊(M_cut : ℝ)⌋₊ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpN, hplt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, Nat.prime_of_mem_primeFactors hpN⟩
        rw [Nat.floor_natCast]; omega
      have hpi := hX₁ (M_cut : ℝ) hM_geX₁
      have hlogM_ge' : Real.log (k : ℝ) / 4 ≤ Real.log (M_cut : ℝ) := hlogM_ge
      calc (P.card : ℝ)
          ≤ ((primesLE ⌊(M_cut : ℝ)⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubP
        _ ≤ (1 + 1) * ((M_cut : ℝ) / Real.log (M_cut : ℝ)) := hpi
        _ ≤ (1 + 1) * ((M_cut : ℝ) / (Real.log (k : ℝ) / 4)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg M_cut)
              (by linarith : (0 : ℝ) < Real.log (k : ℝ) / 4) hlogM_ge'
        _ = 8 * ((M_cut : ℝ) / Real.log (k : ℝ)) := by ring
        _ ≤ 8 * ((η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) / Real.log (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div_of_nonneg_right hM_le_R hlogk_pos.le
        _ = 8 * η ^ 3 * (Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / Real.log (k : ℝ)) := by ring
        _ = 8 * η ^ 3 * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
            rw [sqrt_mul_div_eq_sqrt_div hkpos hlogk_pos]
    have hper : ∀ t ∈ Finset.range t₀, sliceTerm t ≤ (P.card : ℝ) * tauTerm t := by
      intro t _
      dsimp only [sliceTerm]
      calc lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1),
            (tauTerm t / lam + 1 - (p : ℝ))
          ≤ lam * ∑ _p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1), (tauTerm t / lam) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) hlam_pos.le
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).one_le
            linarith
        _ = ((P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1)).card : ℝ) * tauTerm t := by
            rw [Finset.sum_const, nsmul_eq_mul]
            field_simp [hlam_pos.ne']
        _ ≤ (P.card : ℝ) * tauTerm t :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ P)) (tauTerm_pos t).le
    have hlog_t0 : Real.log ((t₀ : ℝ) + 1) ≤ (t₀ : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (t₀ : ℝ) + 1)
      linarith
    calc ∑ t ∈ Finset.range t₀, sliceTerm t
        ≤ ∑ t ∈ Finset.range t₀, (P.card : ℝ) * tauTerm t := Finset.sum_le_sum hper
      _ = (P.card : ℝ) * ∑ t ∈ Finset.range t₀, tauTerm t := by rw [← Finset.mul_sum]
      _ = (P.card : ℝ) * Real.log ((t₀ : ℝ) + 1) := by rw [sum_tauTerm_eq_log]
      _ ≤ (8 * η ^ 3 * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 / η ^ 2) :=
          mul_le_mul hcardP (hlog_t0.trans ht₀_le) (Real.log_nonneg (by linarith)) (by positivity)
      _ = 16 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
          field_simp [hη0.ne']; ring
  -- Part 2: `t ∈ Ico t₀ E`, split at `K8 = k^(1/8)`!
  let K8 : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (k : ℝ)))
  have hK8_pos : 0 < K8 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hkpos))
  have hK8_sq : K8 ^ 2 = Real.sqrt (Real.sqrt (k : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hlogK8 : Real.log K8 = Real.log (k : ℝ) / 8 := by
    dsimp only [K8]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hkpos.le]
    ring
  let S_A : Finset ℕ := (Finset.Ico t₀ E).filter fun t : ℕ => K8 ≤ tauTerm t / lam + 1
  let S_B : Finset ℕ := (Finset.Ico t₀ E).filter fun t : ℕ => ¬ (K8 ≤ tauTerm t / lam + 1)
  have hsplit_AB : ∑ t ∈ Finset.Ico t₀ E, sliceTerm t =
      (∑ t ∈ S_A, sliceTerm t) + (∑ t ∈ S_B, sliceTerm t) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico t₀ E) _ sliceTerm).symm
  -- Subcase A: `K8 ≤ X_t`
  have hpartA : ∑ t ∈ S_A, sliceTerm t ≤ 32 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    have hperA : ∀ t ∈ S_A, sliceTerm t ≤ (32 / (lam * Real.log (k : ℝ))) * tauTerm t ^ 2 := by
      intro t ht
      have hXt_ge : K8 ≤ tauTerm t / lam + 1 := (Finset.mem_filter.mp ht).2
      let Xt : ℝ := tauTerm t / lam + 1
      have hXt_X₀ : X₀ ≤ Xt := hX₀_le.trans hXt_ge
      have hXt_4 : 4 ≤ Xt := hX₀4.trans hXt_X₀
      have hXt_le2 : Xt ≤ 2 * (tauTerm t / lam) := by
        have : 1 ≤ tauTerm t / lam := by linarith
        linarith
      have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ Xt) ⊆ primesLE ⌊Xt⌋₊ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hple⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hple),
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1⟩
      have hsum_le : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ Xt), (Xt - (p : ℝ)) ≤
          2 * Xt ^ 2 / (2 * Real.log Xt) := by
        calc ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ Xt), (Xt - (p : ℝ))
            ≤ ∑ p ∈ primesLE ⌊Xt⌋₊, (Xt - (p : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
              have hpX : (p : ℝ) ≤ Xt :=
                (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans
                  (Nat.floor_le (by linarith))
              linarith
          _ ≤ (1 + 1) * Xt ^ 2 / (2 * Real.log Xt) := hsum_p Xt hXt_X₀
          _ = 2 * Xt ^ 2 / (2 * Real.log Xt) := by ring
      have hlogXt_ge : Real.log (k : ℝ) / 8 ≤ Real.log Xt := by
        rw [← hlogK8]; exact Real.log_le_log hK8_pos hXt_ge
      have hXt_sq : Xt ^ 2 ≤ 4 * (tauTerm t / lam) ^ 2 := by
        calc Xt ^ 2 ≤ (2 * (tauTerm t / lam)) ^ 2 := pow_le_pow_left₀ (by linarith) hXt_le2 2
          _ = 4 * (tauTerm t / lam) ^ 2 := by ring
      dsimp only [sliceTerm]
      calc lam * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ Xt), (Xt - (p : ℝ))
          ≤ lam * (2 * Xt ^ 2 / (2 * Real.log Xt)) := mul_le_mul_of_nonneg_left hsum_le hlam_pos.le
        _ = lam * (Xt ^ 2 / Real.log Xt) := by ring
        _ ≤ lam * (Xt ^ 2 / (Real.log (k : ℝ) / 8)) := by
            refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hlogXt_ge
        _ ≤ lam * ((4 * (tauTerm t / lam) ^ 2) / (Real.log (k : ℝ) / 8)) := by
            refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
            exact div_le_div_of_nonneg_right hXt_sq (by positivity)
        _ = (32 / (lam * Real.log (k : ℝ))) * tauTerm t ^ 2 := by
            field_simp [hlam_pos.ne', hlogk_pos.ne']; ring
    calc ∑ t ∈ S_A, sliceTerm t
        ≤ ∑ t ∈ S_A, (32 / (lam * Real.log (k : ℝ))) * tauTerm t ^ 2 := Finset.sum_le_sum hperA
      _ = (32 / (lam * Real.log (k : ℝ))) * ∑ t ∈ S_A, tauTerm t ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (32 / (lam * Real.log (k : ℝ))) * ∑ t ∈ Finset.Ico t₀ E, tauTerm t ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
      _ ≤ (32 / (lam * Real.log (k : ℝ))) * η ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((sum_tauTerm_sq_Ico_le ht₀_ge1).trans h1t₀_le) (by positivity)
      _ = 32 * η * (Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / Real.log (k : ℝ)) := by
          dsimp only [lam]
          field_simp [hη0.ne', hlogk_pos.ne']
      _ = 32 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
          rw [sqrt_mul_div_eq_sqrt_div hkpos hlogk_pos]
  -- Subcase B: `X_t < K8`
  have hpartB : ∑ t ∈ S_B, sliceTerm t ≤ η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    let S_B_act : Finset ℕ := S_B.filter fun t : ℕ => 2 ≤ tauTerm t / lam + 1
    have hSB_eq : ∑ t ∈ S_B, sliceTerm t = ∑ t ∈ S_B_act, sliceTerm t := by
      rw [← Finset.sum_filter_add_sum_filter_not S_B (fun t : ℕ => 2 ≤ tauTerm t / lam + 1)]
      have hzero : ∑ t ∈ S_B.filter (fun t : ℕ => ¬ (2 ≤ tauTerm t / lam + 1)), sliceTerm t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hlt2 : tauTerm t / lam + 1 < 2 := not_le.mp (Finset.mem_filter.mp ht).2
        have hemp : P.filter (fun p : ℕ => (p : ℝ) ≤ tauTerm t / lam + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          linarith
        simp [sliceTerm, hemp]
      rw [hzero, add_zero]
    have hact_sub : S_B_act ⊆ Finset.range ⌊1 / lam⌋₊ := by
      intro t ht
      have hge2 : 2 ≤ tauTerm t / lam + 1 := (Finset.mem_filter.mp ht).2
      have h1 : lam ≤ tauTerm t := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ tauTerm t / lam) hlam_pos.le
        rwa [div_mul_cancel₀ _ hlam_pos.ne', one_mul] at this
      have h2 : lam ≤ 1 / ((t : ℝ) + 1) := h1.trans (tauTerm_le_inv t)
      have h3 : (t : ℝ) + 1 ≤ 1 / lam := by
        rw [le_div_iff₀ hlam_pos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)).mp h2
        linarith
      have h4 : t + 1 ≤ ⌊1 / lam⌋₊ := Nat.le_floor (by exact_mod_cast h3)
      exact Finset.mem_range.mpr (by omega)
    have hact_card : (S_B_act.card : ℝ) ≤ 1 / lam := by
      calc (S_B_act.card : ℝ) ≤ ((Finset.range ⌊1 / lam⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hact_sub
        _ = (⌊1 / lam⌋₊ : ℝ) := by simp
        _ ≤ 1 / lam := Nat.floor_le (by positivity)
    have hperB : ∀ t ∈ S_B_act, sliceTerm t ≤ lam * K8 ^ 2 := by
      intro t ht
      have hltK : tauTerm t / lam + 1 < K8 :=
        not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      let Xt : ℝ := tauTerm t / lam + 1
      have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ Xt) ⊆ Finset.Icc 1 ⌊Xt⌋₊ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hple⟩
        exact Finset.mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1).one_le, Nat.le_floor hple⟩
      have hcard_le : ((P.filter (fun p : ℕ => (p : ℝ) ≤ Xt)).card : ℝ) ≤ K8 := by
        have h1 : (P.filter (fun p : ℕ => (p : ℝ) ≤ Xt)).card ≤ ⌊Xt⌋₊ := by
          calc (P.filter (fun p : ℕ => (p : ℝ) ≤ Xt)).card ≤ (Finset.Icc 1 ⌊Xt⌋₊).card :=
                Finset.card_le_card hsub
            _ = ⌊Xt⌋₊ := by simp
        have hXt_nn : 0 ≤ Xt := by
          have := (tauTerm_pos t).le
          dsimp only [Xt]; positivity
        exact ((Nat.cast_le.mpr h1).trans (Nat.floor_le hXt_nn)).trans hltK.le
      dsimp only [sliceTerm]
      refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
      calc ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ Xt), (Xt - (p : ℝ))
          ≤ ∑ _p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ Xt), K8 :=
            Finset.sum_le_sum fun p _ => by have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; linarith
        _ = ((P.filter (fun p : ℕ => (p : ℝ) ≤ Xt)).card : ℝ) * K8 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K8 * K8 := mul_le_mul_of_nonneg_right hcard_le hK8_pos.le
        _ = K8 ^ 2 := (sq K8).symm
    rw [hSB_eq]
    calc ∑ t ∈ S_B_act, sliceTerm t
        ≤ ∑ _t ∈ S_B_act, (lam * K8 ^ 2) := Finset.sum_le_sum hperB
      _ = (S_B_act.card : ℝ) * (lam * K8 ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / lam) * (lam * K8 ^ 2) := mul_le_mul_of_nonneg_right hact_card (by positivity)
      _ = K8 ^ 2 := by field_simp [hlam_pos.ne']
      _ = Real.sqrt (Real.sqrt (k : ℝ)) := hK8_sq
      _ ≤ η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := hq_le
  calc Real.log (∏ p ∈ P, ((e p : ℝ) + 1))
      ≤ lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) + ∑ t ∈ Finset.range E, sliceTerm t := hml
    _ = lam * (∑ p ∈ P, (e p : ℝ) * ((p : ℝ) - 1)) +
        ((∑ t ∈ Finset.range t₀, sliceTerm t) + ((∑ t ∈ S_A, sliceTerm t) + (∑ t ∈ S_B, sliceTerm t))) := by
        rw [hsplit_E, Finset.sum_union hdisj_E, hsplit_AB]
    _ ≤ η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) +
        (16 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) +
          (32 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) +
            η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)))) := by linarith
    _ = 50 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by ring

/-- Exact elementary induction: `∑ t ∈ range R, √t ≤ (2/3) * R * √R`. -/
lemma sum_sqrt_range_le (R : ℕ) :
    ∑ t ∈ Finset.range R, Real.sqrt (t : ℝ) ≤ (2 / 3 : ℝ) * (R : ℝ) * Real.sqrt (R : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have hstep : (2 / 3 : ℝ) * (R : ℝ) * Real.sqrt (R : ℝ) + Real.sqrt (R : ℝ) ≤
        (2 / 3 : ℝ) * ((R + 1 : ℕ) : ℝ) * Real.sqrt ((R + 1 : ℕ) : ℝ) := by
      have hL : 0 ≤ (2 * (R : ℝ) + 3) * Real.sqrt (R : ℝ) := by positivity
      have hR : 0 ≤ 2 * ((R : ℝ) + 1) * Real.sqrt ((R : ℝ) + 1) := by positivity
      have hsq : ((2 * (R : ℝ) + 3) * Real.sqrt (R : ℝ)) ^ 2 ≤
          (2 * ((R : ℝ) + 1) * Real.sqrt ((R : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg R), Real.sq_sqrt (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
      have hle : (2 * (R : ℝ) + 3) * Real.sqrt (R : ℝ) ≤
          2 * ((R : ℝ) + 1) * Real.sqrt ((R : ℝ) + 1) := by
        nlinarith [sq_nonneg ((2 * (R : ℝ) + 3) * Real.sqrt (R : ℝ) -
          2 * ((R : ℝ) + 1) * Real.sqrt ((R : ℝ) + 1))]
      push_cast
      linarith
    linarith

/-- Exact discrete `2/3` integral inequality: for every `R ≤ k`,
`(∑ t ∈ range R, √t) + (k - R) * √R ≤ (2/3) * k * √k`. -/
lemma sum_sqrt_plus_tail_le {R k : ℕ} (hRk : R ≤ k) :
    (∑ t ∈ Finset.range R, Real.sqrt (t : ℝ)) + ((k - R : ℕ) : ℝ) * Real.sqrt (R : ℝ) ≤
      (2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) := by
  have h1 := sum_sqrt_range_le R
  have hsub : ((k - R : ℕ) : ℝ) = (k : ℝ) - (R : ℝ) := Nat.cast_sub hRk
  rw [hsub]
  set u := Real.sqrt (R : ℝ)
  set v := Real.sqrt (k : ℝ)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (R : ℝ) := Real.sq_sqrt (Nat.cast_nonneg R)
  have hv2 : v ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  have hfact : 0 ≤ (v - u) ^ 2 * (2 * v + u) := mul_nonneg (sq_nonneg _) (by linarith)
  have hcub : (2 / 3 : ℝ) * u ^ 3 + (v ^ 2 - u ^ 2) * u ≤ (2 / 3 : ℝ) * v ^ 3 := by nlinarith
  have hL : (2 / 3 : ℝ) * (R : ℝ) * u + ((k : ℝ) - (R : ℝ)) * u =
      (2 / 3 : ℝ) * u ^ 3 + (v ^ 2 - u ^ 2) * u := by
    rw [← hu2, ← hv2]; ring
  have hR : (2 / 3 : ℝ) * (k : ℝ) * v = (2 / 3 : ℝ) * v ^ 3 := by
    rw [← hv2]; ring
  linarith

/-- Subadditivity of `Real.sqrt` on nonnegative reals. -/
lemma sqrt_add_le_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Helper 1 for `bbmst_main`: basic large-`k` bounds on `M_cut` and `K_fn`. -/
lemma bbmst_hev_base {η X₀ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    let M_cut : ℕ → ℕ := fun k => ⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊
    let K_fn : ℕ → ℕ := fun k => max 1 ⌈η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌉₊
    ∀ᶠ k : ℕ in atTop,
      Real.exp 4 ≤ (k : ℝ) ∧
      max X₀ (2 / η + 4) ≤ (M_cut k : ℝ) ∧
      (1 - η) * (Real.log (k : ℝ) / 2) ≤ Real.log (M_cut k : ℝ) ∧
      η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / 2 ≤ ((M_cut k - 1 : ℕ) : ℝ) ∧
      η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (K_fn k : ℝ) ∧
      (K_fn k : ℝ) ≤ 2 * η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
  intro M_cut K_fn
  have hsq_inf : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) atTop atTop :=
    Tendsto.comp Real.tendsto_sqrt_atTop
      (Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hM_inf : Tendsto (fun k : ℕ => (M_cut k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop (pow_pos hη0 3) hsq_inf))
  have h1 : ∀ᶠ k : ℕ in atTop, Real.exp 4 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have h2 : ∀ᶠ k : ℕ in atTop, max X₀ (2 / η + 4) ≤ (M_cut k : ℝ) :=
    hM_inf.eventually (eventually_ge_atTop _)
  have h3 : ∀ᶠ k : ℕ in atTop, (1 - η) * (Real.log (k : ℝ) / 2) ≤ Real.log (M_cut k : ℝ) := by
    have hrp : Tendsto (fun x : ℝ => x ^ (η / 2)) atTop atTop := tendsto_rpow_atTop (by linarith)
    filter_upwards [(hrp.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4 / η ^ 3)), h1] with k hkp hk1
    dsimp only [Function.comp_apply] at hkp
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hk1
    have hlog1 : 1 ≤ Real.log (k : ℝ) := by
      have : (4 : ℝ) ≤ Real.log (k : ℝ) := by
        rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hk1
      linarith
    have hpow_ge : 4 * (k : ℝ) ^ ((1 - η) / 2) ≤ η ^ 3 * Real.sqrt (k : ℝ) := by
      have hmul : (k : ℝ) ^ ((1 - η) / 2) * (k : ℝ) ^ (η / 2) = Real.sqrt (k : ℝ) := by
        rw [← Real.rpow_add hkpos, show (1 - η) / 2 + η / 2 = (1 / 2 : ℝ) by ring, Real.sqrt_eq_rpow]
      have h1' : (4 / η ^ 3) * (k : ℝ) ^ ((1 - η) / 2) ≤ (k : ℝ) ^ (η / 2) * (k : ℝ) ^ ((1 - η) / 2) :=
        mul_le_mul_of_nonneg_right hkp (Real.rpow_nonneg hkpos.le _)
      rw [mul_comm ((k : ℝ) ^ (η / 2)), hmul] at h1'
      have h2' := mul_le_mul_of_nonneg_left h1' (pow_pos hη0 3).le
      have h3' : η ^ 3 * ((4 / η ^ 3) * (k : ℝ) ^ ((1 - η) / 2)) = 4 * (k : ℝ) ^ ((1 - η) / 2) := by
        field_simp [(pow_pos hη0 3).ne']
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 - η) / 2) :=
      Real.one_le_rpow (le_trans (Real.one_le_exp (by norm_num)) hk1) (by linarith)
    have hsq_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hM_ge_pow : (k : ℝ) ^ ((1 - η) / 2) ≤ (M_cut k : ℝ) := by
      have hlt := Nat.lt_floor_add_one (η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)))
      have hge : 4 * (k : ℝ) ^ ((1 - η) / 2) ≤ η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) :=
        hpow_ge.trans (mul_le_mul_of_nonneg_left hsq_le (pow_pos hη0 3).le)
      dsimp only [M_cut]; linarith
    have hlog_eq : Real.log ((k : ℝ) ^ ((1 - η) / 2)) = (1 - η) * (Real.log (k : ℝ) / 2) := by
      rw [Real.log_rpow hkpos]; ring
    rw [← hlog_eq]
    exact Real.log_le_log (Real.rpow_pos_of_pos hkpos _) hM_ge_pow
  have h4 : ∀ᶠ k : ℕ in atTop,
      η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / 2 ≤ ((M_cut k - 1 : ℕ) : ℝ) := by
    filter_upwards [h2] with k hk
    have h2eta : (0 : ℝ) < 2 / η := div_pos (by norm_num) hη0
    have hM4 : (4 : ℝ) ≤ (M_cut k : ℝ) := le_trans (by linarith) ((le_max_right _ _).trans hk)
    have hM1 : 1 ≤ M_cut k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (M_cut k : ℝ))
    have hsub : ((M_cut k - 1 : ℕ) : ℝ) = (M_cut k : ℝ) - 1 := by simpa using Nat.cast_sub hM1
    have hlt := Nat.lt_floor_add_one (η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)))
    rw [hsub]
    dsimp only [M_cut] at hlt ⊢
    linarith
  have h5 : ∀ᶠ k : ℕ in atTop,
      η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (K_fn k : ℝ) ∧
      (K_fn k : ℝ) ≤ 2 * η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
    filter_upwards [(Tendsto.const_mul_atTop (pow_pos hη0 5) hsq_inf).eventually
        (eventually_ge_atTop (2 : ℝ))] with k hk
    have hge1 : 1 ≤ ⌈η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌉₊ := by
      exact_mod_cast (le_trans (by norm_num : (1 : ℝ) ≤ 2) (hk.trans (Nat.le_ceil _)))
    have hKeq : K_fn k = ⌈η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌉₊ := max_eq_right hge1
    rw [hKeq]
    refine ⟨Nat.le_ceil _, ?_⟩
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)))
    linarith
  filter_upwards [h1, h2, h3, h4, h5] with k h1k h2k h3k h4k ⟨h5a, h5b⟩
  exact ⟨h1k, h2k, h3k, h4k, h5a, h5b⟩

/-- Helper 2 for `bbmst_main`: large-`k` error bounds for `Δ` and metadata terms. -/
lemma bbmst_hev_err {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∀ᶠ k : ℕ in atTop,
      ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (Real.sqrt (k : ℝ) + 2) +
        ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) ^ 2 + 1 ≤ η ^ 2 * (k : ℝ) ∧
      (k : ℝ) * (Real.log 2 + Real.log 2) +
        ((1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
          (((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1)) + 1) +
        ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * Real.log 2 +
        Real.log ((k : ℝ) + 1) ≤
        η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) := by
  have hlog_inf : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqlog_inf : Tendsto (fun k : ℕ => Real.sqrt (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_inf
  have hdiv_inf : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) atTop atTop := by
    have hlim : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
      exact h0.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => Real.sqrt (Real.log (k : ℝ)) / Real.sqrt (k : ℝ)) atTop (nhds 0) := by
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hlim
      simp only [Real.sqrt_zero] at hsq
      refine hsq.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))] with k hk
      dsimp only [Function.comp_apply]
      have h1k : (1 : ℝ) ≤ (k : ℝ) := le_trans (Real.one_le_exp (by norm_num)) hk
      rw [Real.sqrt_div (Real.log_nonneg h1k)]
    have hpos : ∀ᶠ k : ℕ in atTop, 0 < Real.sqrt (Real.log (k : ℝ)) / Real.sqrt (k : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (Real.exp 1))] with k hk
      have h1k : (1 : ℝ) < (k : ℝ) := lt_trans (Real.one_lt_exp_iff.mpr (by norm_num)) hk
      exact div_pos (Real.sqrt_pos.mpr (Real.log_pos h1k))
        (Real.sqrt_pos.mpr (lt_trans (Real.exp_pos 1) hk))
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 hpos)
    refine hinv.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (Real.exp 1))] with k _
    simp [inv_div]
  have he1 : ∀ᶠ k : ℕ in atTop,
      ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (Real.sqrt (k : ℝ) + 2) +
        ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) ^ 2 + 1 ≤ η ^ 2 * (k : ℝ) := by
    filter_upwards [hsqlog_inf.eventually (eventually_ge_atTop (12 / η ^ 5)),
        hlog_inf.eventually (eventually_ge_atTop (12 / η ^ 8)),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (Real.exp 4) (4 / η ^ 2)))]
        with k hsqL hL hk
    have hk_exp : Real.exp 4 ≤ (k : ℝ) := (le_max_left _ _).trans hk
    have hk_big : 4 / η ^ 2 ≤ (k : ℝ) := (le_max_right _ _).trans hk
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hk_exp
    have hlog_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hk_exp)
    have hsqlog_pos : 0 < Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hsqk_ge2 : 2 ≤ Real.sqrt (k : ℝ) := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) hk_exp
      calc (2 : ℝ) = Real.sqrt 4 := by rw [← show (2 : ℝ)^2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hk4
    have hterm1 : ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (Real.sqrt (k : ℝ) + 2) ≤
        (η ^ 2 / 3) * (k : ℝ) := by
      rw [Real.sqrt_div hkpos.le]
      have h1 : Real.sqrt (k : ℝ) + 2 ≤ 2 * Real.sqrt (k : ℝ) := by linarith
      have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
      have hbound : 4 / (η ^ 3 * Real.sqrt (Real.log (k : ℝ))) ≤ η ^ 2 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hsqL (by positivity : (0 : ℝ) ≤ η ^ 5 / 3)
        have hsimp : (η ^ 5 / 3) * (12 / η ^ 5) = 4 := by field_simp [hη0.ne']; ring
        nlinarith
      calc ((2 / η ^ 3) * (Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) * (Real.sqrt (k : ℝ) + 2)
          ≤ ((2 / η ^ 3) * (Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) * (2 * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 / (η ^ 3 * Real.sqrt (Real.log (k : ℝ)))) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = (4 / (η ^ 3 * Real.sqrt (Real.log (k : ℝ)))) * (k : ℝ) := by rw [hksq]
        _ ≤ (η ^ 2 / 3) * (k : ℝ) := mul_le_mul_of_nonneg_right hbound hkpos.le
    have hterm2 : ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) ^ 2 ≤ (η ^ 2 / 3) * (k : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hkpos.le hlog_pos.le)]
      have hbound : (2 / η ^ 3) ^ 2 / Real.log (k : ℝ) ≤ η ^ 2 / 3 := by
        rw [div_le_iff₀ hlog_pos]
        have hmul := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ η ^ 2 / 3)
        have hsimp : (η ^ 2 / 3) * (12 / η ^ 8) = (2 / η ^ 3) ^ 2 := by field_simp [hη0.ne']; ring
        linarith
      calc (2 / η ^ 3) ^ 2 * ((k : ℝ) / Real.log (k : ℝ))
          = ((2 / η ^ 3) ^ 2 / Real.log (k : ℝ)) * (k : ℝ) := by ring
        _ ≤ (η ^ 2 / 3) * (k : ℝ) := mul_le_mul_of_nonneg_right hbound hkpos.le
    have hterm3 : (1 : ℝ) ≤ (η ^ 2 / 3) * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_big (by positivity : (0 : ℝ) ≤ η ^ 2 / 3)
      have hsimp : (η ^ 2 / 3) * (4 / η ^ 2) = 4 / 3 := by field_simp [hη0.ne']
      linarith
    linarith
  have he2 : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) * (Real.log 2 + Real.log 2) +
        ((1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
          (((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1)) + 1) +
        ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * Real.log 2 +
        Real.log ((k : ℝ) + 1) ≤
        η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) := by
    let C_meta : ℝ := 20 / η ^ 8
    filter_upwards [hdiv_inf.eventually (eventually_ge_atTop (C_meta / η)),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 4))] with k hdiv hk_exp
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hk_exp
    have hlog_ge4 : 4 ≤ Real.log (k : ℝ) := by
      rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hk_exp
    have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogk1_le : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) hk_exp
      calc Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; ring
    have hsq_le_k : Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) ≤ (k : ℝ) := by
      have h1 : (k : ℝ) / Real.log (k : ℝ) ≤ (k : ℝ) := div_le_self hkpos.le (by linarith)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := le_trans (Real.one_le_exp (by norm_num)) hk_exp
      calc Real.sqrt ((k : ℝ) / Real.log (k : ℝ))
          ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt h1
        _ ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (k : ℝ) := Real.sqrt_sq hkpos.le
    have hlogk_le_k : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hkpos]
    have hη8_ge1 : (1 : ℝ) ≤ 1 / η ^ 8 := by
      rw [one_le_div (pow_pos hη0 8)]; exact pow_le_one₀ hη0.le (by linarith)
    have hη5_le : 1 / η ^ 5 ≤ 1 / η ^ 8 :=
      one_div_le_one_div_of_le (pow_pos hη0 8) (pow_le_pow_of_le_one hη0.le (by linarith) (by norm_num))
    have hη3_le : 1 / η ^ 3 ≤ 1 / η ^ 8 :=
      one_div_le_one_div_of_le (pow_pos hη0 8) (pow_le_pow_of_le_one hη0.le (by linarith) (by norm_num))
    have hprod_sq : Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) =
        (k : ℝ) / Real.log (k : ℝ) := Real.mul_self_sqrt (div_nonneg hkpos.le hlog_pos.le)
    have hmid : ((1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
          (((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1)) + 1) ≤
        9 * (1 / η ^ 8) * (k : ℝ) := by
      rw [mul_add, mul_one]
      have h1 : ((1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
          (((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1))) ≤
          8 * (1 / η ^ 8) * (k : ℝ) := by
        have ha : ((1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
            (((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1))) =
            4 * (1 / η ^ 8) * (Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) *
              Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * Real.log ((k : ℝ) + 1) := by ring
        rw [ha, hprod_sq]
        calc 4 * (1 / η ^ 8) * ((k : ℝ) / Real.log (k : ℝ)) * Real.log ((k : ℝ) + 1)
            ≤ 4 * (1 / η ^ 8) * ((k : ℝ) / Real.log (k : ℝ)) * (2 * Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogk1_le (by positivity)
          _ = 8 * (1 / η ^ 8) * (k : ℝ) := by field_simp [hlog_pos.ne']; ring
      have h2 : (1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) ≤ (1 / η ^ 8) * (k : ℝ) :=
        mul_le_mul hη5_le hsq_le_k (Real.sqrt_nonneg _) (by positivity)
      linarith
    have ha : (k : ℝ) * (Real.log 2 + Real.log 2) ≤ 2 * (1 / η ^ 8) * (k : ℝ) := by
      have : Real.log 2 + Real.log 2 ≤ 2 * (1 / η ^ 8) := by linarith
      nlinarith
    have hb : ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * Real.log 2 ≤
        2 * (1 / η ^ 8) * (k : ℝ) := by
      have h1 : (1 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) ≤ (1 / η ^ 8) * (k : ℝ) :=
        mul_le_mul hη3_le hsq_le_k (Real.sqrt_nonneg _) (by positivity)
      have h2 : (2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) ≤ 2 * (1 / η ^ 8) * (k : ℝ) := by
        rw [show (2 : ℝ) / η ^ 3 = 2 * (1 / η ^ 3) by ring]; linarith
      have h3 : 0 ≤ (2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by positivity
      nlinarith
    have hc : Real.log ((k : ℝ) + 1) ≤ 2 * (1 / η ^ 8) * (k : ℝ) := by nlinarith
    have hLHS_le : (k : ℝ) * (Real.log 2 + Real.log 2) +
          ((1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
            (((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1)) + 1) +
          ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * Real.log 2 +
          Real.log ((k : ℝ) + 1) ≤ C_meta * (k : ℝ) := by
      have hC_eq : C_meta * (k : ℝ) = 20 * (1 / η ^ 8) * (k : ℝ) := by dsimp only [C_meta]; ring
      have hpos8 : 0 ≤ (1 / η ^ 8) * (k : ℝ) := by positivity
      linarith
    have hRHS_ge : C_meta * (k : ℝ) ≤ η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) := by
      have h1 : C_meta ≤ η * (Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) :=
        ((div_le_iff₀ hη0).mp hdiv).trans (by rw [mul_comm])
      calc C_meta * (k : ℝ)
          ≤ (η * (Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hkpos.le
        _ = η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) := by ring
    exact hLHS_le.trans hRHS_ge
  filter_upwards [he1, he2] with k h1 h2
  exact ⟨h1, h2⟩

/-- Helper 3 for `bbmst_main`: simplify `dBig_le_exp` into `F_big x` for large `k`. -/
lemma bbmst_dBig_to_Fbig {η X₀ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (hX₀4 : 4 ≤ X₀)
    (hsum_p : ∀ X : ℝ, X₀ ≤ X →
      ∑ p ∈ primesLE ⌊X⌋₊, (X - (p : ℝ)) ≤ (1 + η) * X ^ 2 / (2 * Real.log X))
    {k M_cut : ℕ} (hlogk_pos : 0 < Real.log (k : ℝ))
    (hM_geX₀ : X₀ ≤ (M_cut : ℝ))
    (hM_ratio : (M_cut : ℝ) / ((M_cut : ℝ) - 1) ≤ 1 + η)
    (hlogM_ge : (1 - η) * (Real.log (k : ℝ) / 2) ≤ Real.log (M_cut : ℝ))
    {N x : ℕ} (W : Finset (CoordIdx N))
    (hwt : ∑ p ∈ N.primeFactors.filter (M_cut ≤ ·), coordMult N W p * (p - 1) ≤ x) :
    (dBig N M_cut W : ℝ) ≤
      Real.exp (((1 + 3 * η) * (2 * Real.sqrt Erdos1189.bbmstTau)) *
        Real.sqrt (((x : ℝ) + 1) / Real.log (k : ℝ))) := by
  let sTau : ℝ := Real.sqrt Erdos1189.bbmstTau
  let κ : ℝ := (1 + 3 * η) * (2 * sTau)
  have hsTau_pos : 0 < sTau := Real.sqrt_pos.mpr bbmstTau_pos
  have hκ_pos : 0 < κ := by positivity
  have hM4 : (4 : ℝ) ≤ (M_cut : ℝ) := hX₀4.trans hM_geX₀
  have hM1_pos : (0 : ℝ) < (M_cut : ℝ) - 1 := by linarith
  have hdb := dBig_le_exp hη0 hX₀4 hsum_p hM_geX₀ W hwt
  refine hdb.trans (Real.exp_le_exp.mpr ?_)
  have hcoeff_sq : (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (1 - η) ≤ (1 + 3 * η) ^ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    have hsq : ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 ≤ (1 + η) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hM1_pos.le) hM_ratio 2
    have h1 : (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 ≤ (1 + η) ^ 3 := by
      calc (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2
          ≤ (1 + η) * (1 + η) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = (1 + η) ^ 3 := by ring
    have h2 : (1 + η) ^ 3 ≤ (1 + 3 * η) ^ 2 * (1 - η) := by
      have hdiff : (1 + 3 * η) ^ 2 * (1 - η) - (1 + η) ^ 3 = 2 * η * (1 - 5 * η ^ 2) := by ring
      have hpos : 0 ≤ 2 * η * (1 - 5 * η ^ 2) := mul_nonneg (by linarith) (by nlinarith)
      linarith
    exact h1.trans h2
  have hinside : 2 * (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
        Erdos1189.bbmstTau * ((x : ℝ) + 1) / Real.log (M_cut : ℝ) ≤
      κ ^ 2 * (((x : ℝ) + 1) / Real.log (k : ℝ)) := by
    have hnum_nn : 0 ≤ 2 * (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
        Erdos1189.bbmstTau * ((x : ℝ) + 1) := by
      have htau := bbmstTau_pos.le
      positivity
    have hden_pos : 0 < (1 - η) * (Real.log (k : ℝ) / 2) := mul_pos (by linarith) (by linarith)
    have h1 : 2 * (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
          Erdos1189.bbmstTau * ((x : ℝ) + 1) / Real.log (M_cut : ℝ) ≤
        2 * (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
          Erdos1189.bbmstTau * ((x : ℝ) + 1) / ((1 - η) * (Real.log (k : ℝ) / 2)) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hlogM_ge
    have h2 : 2 * (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
          Erdos1189.bbmstTau * ((x : ℝ) + 1) / ((1 - η) * (Real.log (k : ℝ) / 2)) =
        ((1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (1 - η)) *
          (4 * Erdos1189.bbmstTau * (((x : ℝ) + 1) / Real.log (k : ℝ))) := by
      field_simp [(by linarith : (1 : ℝ) - η ≠ 0), hlogk_pos.ne']
      ring
    have hκ_sq : κ ^ 2 = (1 + 3 * η) ^ 2 * (4 * Erdos1189.bbmstTau) := by
      dsimp only [κ, sTau]
      rw [mul_pow, mul_pow, Real.sq_sqrt bbmstTau_pos.le]; ring
    rw [h2] at h1
    calc _ ≤ ((1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 / (1 - η)) *
            (4 * Erdos1189.bbmstTau * (((x : ℝ) + 1) / Real.log (k : ℝ))) := h1
      _ ≤ (1 + 3 * η) ^ 2 * (4 * Erdos1189.bbmstTau * (((x : ℝ) + 1) / Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeff_sq (mul_nonneg (mul_nonneg (by norm_num) bbmstTau_pos.le) (by positivity))
      _ = κ ^ 2 * (((x : ℝ) + 1) / Real.log (k : ℝ)) := by rw [hκ_sq]; ring
  calc Real.sqrt (2 * (1 + η) * ((M_cut : ℝ) / ((M_cut : ℝ) - 1)) ^ 2 *
          Erdos1189.bbmstTau * ((x : ℝ) + 1) / Real.log (M_cut : ℝ))
      ≤ Real.sqrt (κ ^ 2 * (((x : ℝ) + 1) / Real.log (k : ℝ))) := Real.sqrt_le_sqrt hinside
    _ = κ * Real.sqrt (((x : ℝ) + 1) / Real.log (k : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ_pos.le]

set_option maxHeartbeats 480000 in
/-- The same leading constant bounds the size of the selected packet. -/
theorem volume_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (volume k : ℝ) ≤
      Real.exp ((4 * Real.sqrt Erdos1189.bbmstTau / 3 + ε) *
        ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log k))) := by
  intro ε hε
  let sTau : ℝ := Real.sqrt Erdos1189.bbmstTau
  have hsTau_pos : 0 < sTau := Real.sqrt_pos.mpr bbmstTau_pos
  let η : ℝ := min (1 / 10) (ε / (15 * sTau + 60))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη1 : η ≤ 1 / 10 := min_le_left _ _
  have hη_eps : η * (15 * sTau + 58) ≤ ε := by
    have h1 : η ≤ ε / (15 * sTau + 60) := min_le_right _ _
    have h2 : η * (15 * sTau + 60) ≤ ε := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  obtain ⟨X₀, hX₀4, hsum_p⟩ := sum_primes_sub_le (δ := η) hη0
  let M_cut : ℕ → ℕ := fun k => ⌊η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌋₊
  let C_fn : ℕ → ℕ := fun k => Nat.sqrt k + 2
  let K_fn : ℕ → ℕ := fun k => max 1 ⌈η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))⌉₊
  filter_upwards [dSmall_le_exp hη0 hη1, bbmst_hev_base (X₀ := X₀) hη0 hη1, bbmst_hev_err hη0 hη1,
      plan_analytic hη0 hη1] with
      k hdSm ⟨hk_exp, hM_ge, hlogM_ge, hM1_ge, hK_ge, hK_le⟩ ⟨hDelta_le, hMeta_le⟩ hpl
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hk_exp
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := le_trans (Real.one_le_exp (by norm_num)) hk_exp
    exact_mod_cast this
  have hlogk_ge4 : 4 ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hk_exp
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hM_geX₀ : X₀ ≤ (M_cut k : ℝ) := (le_max_left _ _).trans hM_ge
  have hM_ge_eta : 2 / η + 4 ≤ (M_cut k : ℝ) := (le_max_right _ _).trans hM_ge
  have hM2 : 2 ≤ M_cut k := by
    have : (2 : ℝ) ≤ (M_cut k : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hη0]
    exact_mod_cast this
  have hK1 : 1 ≤ K_fn k := le_max_left _ _
  have hM_ratio : (M_cut k : ℝ) / ((M_cut k : ℝ) - 1) ≤ 1 + η := by
    have h1eta : 0 < 1 / η := div_pos one_pos hη0
    have hM1_pos : (0 : ℝ) < (M_cut k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M_cut k : ℝ) := by exact_mod_cast hM2
      linarith
    rw [div_le_iff₀ hM1_pos]
    have h1 : 1 / η + 1 ≤ (M_cut k : ℝ) := by
      have h2eq : (2 : ℝ) / η = 1 / η + 1 / η := by ring
      linarith
    have h2 : 1 + η ≤ η * (M_cut k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hη0.le
      have hsimp : η * (1 / η + 1) = 1 + η := by field_simp [hη0.ne']
      linarith
    linarith
  let κ : ℝ := (1 + 3 * η) * (2 * sTau)
  have hκ_pos : 0 < κ := by positivity
  let F_small : ℝ := Real.exp (50 * η * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)))
  let F_big : ℕ → ℝ := fun x => Real.exp (κ * Real.sqrt (((x : ℝ) + 1) / Real.log (k : ℝ)))
  have h_big_ok : ∀ N, 0 < N → 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ k →
      ∀ W : Finset (CoordIdx N), W ⊆ bigCoords N (M_cut k) → ∀ x : ℕ,
      (∑ p ∈ N.primeFactors.filter (M_cut k ≤ ·), coordMult N W p * (p - 1)) ≤ x →
      (dBig N (M_cut k) W : ℝ) ≤ F_big x := fun N _ _ W _ x hwt =>
    bbmst_dBig_to_Fbig hη0 hη1 hX₀4 hsum_p hlogk_pos hM_geX₀ hM_ratio hlogM_ge W hwt
  have hfs1 : 1 ≤ F_small := Real.one_le_exp (by positivity)
  have hfb1 : ∀ t, 1 ≤ F_big t := fun t => Real.one_le_exp (by positivity)
  have hvol : (volume k : ℝ) ≤ (packet k (M_cut k) (C_fn k) (K_fn k)).1 := by
    exact Nat.cast_le.mpr (hpl _ _ hkpos rfl hM2 hK1 hM1_ge hK_ge hK_le)
  have hcount := hvol.trans (packet_bound (C:=C_fn k) (K:=K_fn k) hM2 hfs1 hfb1 hdSm h_big_ok)
  clear hvol hpl
  set B : ℕ := k / (M_cut k - 1)
  set S_max : ℕ := k / K_fn k
  have hB_le : (B : ℝ) ≤ (2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    have hM1_pos : (0 : ℝ) < ((M_cut k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ M_cut k - 1 := by omega
      exact_mod_cast this
    have h1 : (B : ℝ) ≤ (k : ℝ) / ((M_cut k - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hM1_pos]; exact_mod_cast Nat.div_mul_le_self k (M_cut k - 1)
    calc (B : ℝ) ≤ (k : ℝ) / ((M_cut k - 1 : ℕ) : ℝ) := h1
      _ ≤ (k : ℝ) / (η ^ 3 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / 2) :=
          div_le_div_of_nonneg_left hkpos.le (by positivity) hM1_ge
      _ = (2 / η ^ 3) * ((k : ℝ) / Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) := by
          field_simp [hη0.ne']
      _ = (2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
          rw [div_sqrt_mul_eq_sqrt_div hkpos hlogk_pos]
  have hS_le : (S_max : ℝ) ≤ (1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    have hK_pos : (0 : ℝ) < (K_fn k : ℝ) := by exact_mod_cast hK1
    have h1 : (S_max : ℝ) ≤ (k : ℝ) / (K_fn k : ℝ) := by
      rw [le_div_iff₀ hK_pos]; exact_mod_cast Nat.div_mul_le_self k (K_fn k)
    calc (S_max : ℝ) ≤ (k : ℝ) / (K_fn k : ℝ) := h1
      _ ≤ (k : ℝ) / (η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) :=
          div_le_div_of_nonneg_left hkpos.le (by positivity) hK_ge
      _ = (1 / η ^ 5) * ((k : ℝ) / Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) := by
          field_simp [hη0.ne']
      _ = (1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
          rw [div_sqrt_mul_eq_sqrt_div hkpos hlogk_pos]
  let Δ : ℝ := (B : ℝ) * ((C_fn k : ℝ) + (K_fn k : ℝ)) + (B : ℝ) ^ 2 + 1
  have hΔ_le : Δ ≤ 5 * η ^ 2 * (k : ℝ) := by
    have hC_le : (C_fn k : ℝ) ≤ Real.sqrt (k : ℝ) + 2 := by
      dsimp only [C_fn]; push_cast
      have h1 : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hkpos.le, sq]
        exact_mod_cast Nat.sqrt_le k
      linarith
    have hBK_le : (B : ℝ) * (K_fn k : ℝ) ≤ 4 * η ^ 2 * (k : ℝ) := by
      calc (B : ℝ) * (K_fn k : ℝ)
          ≤ ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
              (2 * η ^ 5 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) :=
            mul_le_mul hB_le hK_le (Nat.cast_nonneg _) (by positivity)
        _ = 4 * η ^ 2 * (Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) *
              Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) := by field_simp [hη0.ne']; ring
        _ = 4 * η ^ 2 * (k : ℝ) := by
            rw [← Real.sqrt_mul (div_nonneg hkpos.le hlogk_pos.le)]
            have : (k : ℝ) / Real.log (k : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ 2 := by
              field_simp [hlogk_pos.ne']
            rw [this, Real.sqrt_sq hkpos.le]
    have hBC_B2 : (B : ℝ) * (C_fn k : ℝ) + (B : ℝ) ^ 2 + 1 ≤ η ^ 2 * (k : ℝ) := by
      have h1 : (B : ℝ) * (C_fn k : ℝ) ≤
          ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (Real.sqrt (k : ℝ) + 2) :=
        mul_le_mul hB_le hC_le (Nat.cast_nonneg _) (by positivity)
      have h2 : (B : ℝ) ^ 2 ≤ ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2
      linarith
    dsimp only [Δ]; linarith
  have hsqrtΔ_le : Real.sqrt Δ ≤ 3 * η * Real.sqrt (k : ℝ) := by
    have hΔ9 : Δ ≤ 9 * η ^ 2 * (k : ℝ) := by
      have : 0 ≤ η ^ 2 * (k : ℝ) := by positivity
      linarith
    calc Real.sqrt Δ ≤ Real.sqrt (9 * η ^ 2 * (k : ℝ)) := Real.sqrt_le_sqrt hΔ9
      _ = Real.sqrt ((3 * η) ^ 2 * (k : ℝ)) := by congr 1; ring
      _ = 3 * η * Real.sqrt (k : ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hR_term : ∀ R ∈ Finset.range (k + 1),
      (∏ t ∈ Finset.range R, F_big (t + B * C_fn k)) *
        (F_big (R + B * (C_fn k + K_fn k) + B ^ 2)) ^ (k - R) ≤
        Real.exp (κ * (2 / 3 + 3 * η) * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by
    intro R hR
    have hRk : R ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
    have hprod_eq : (∏ t ∈ Finset.range R, F_big (t + B * C_fn k)) *
          (F_big (R + B * (C_fn k + K_fn k) + B ^ 2)) ^ (k - R) =
        Real.exp ((κ / Real.sqrt (Real.log (k : ℝ))) *
          ((∑ t ∈ Finset.range R, Real.sqrt ((t : ℝ) + ((B * C_fn k : ℕ) : ℝ) + 1)) +
            ((k - R : ℕ) : ℝ) * Real.sqrt ((R : ℝ) + Δ))) := by
      dsimp only [F_big]
      rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have h1 : ∀ t, κ * Real.sqrt ((((t + B * C_fn k : ℕ) : ℝ) + 1) / Real.log (k : ℝ)) =
          (κ / Real.sqrt (Real.log (k : ℝ))) * Real.sqrt ((t : ℝ) + ((B * C_fn k : ℕ) : ℝ) + 1) := by
        intro t
        rw [Real.sqrt_div (by positivity), Nat.cast_add]
        ring
      have h2 : κ * Real.sqrt ((((R + B * (C_fn k + K_fn k) + B ^ 2 : ℕ) : ℝ) + 1) / Real.log (k : ℝ)) =
          (κ / Real.sqrt (Real.log (k : ℝ))) * Real.sqrt ((R : ℝ) + Δ) := by
        rw [Real.sqrt_div (by positivity)]
        have heq : (((R + B * (C_fn k + K_fn k) + B ^ 2 : ℕ) : ℝ) + 1) = (R : ℝ) + Δ := by
          dsimp only [Δ]; push_cast; ring
        rw [heq]; ring
      simp_rw [h1, h2, ← Finset.mul_sum]
      ring
    rw [hprod_eq]
    refine Real.exp_le_exp.mpr ?_
    have hBC_le : ((B * C_fn k : ℕ) : ℝ) + 1 ≤ Δ := by
      dsimp only [Δ]; push_cast
      have : (0 : ℝ) ≤ (B : ℝ) * (K_fn k : ℝ) + (B : ℝ) ^ 2 := by positivity
      linarith
    have hinner : (∑ t ∈ Finset.range R, Real.sqrt ((t : ℝ) + ((B * C_fn k : ℕ) : ℝ) + 1)) +
          ((k - R : ℕ) : ℝ) * Real.sqrt ((R : ℝ) + Δ) ≤
        (2 / 3 + 3 * η) * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hs1 : ∑ t ∈ Finset.range R, Real.sqrt ((t : ℝ) + ((B * C_fn k : ℕ) : ℝ) + 1) ≤
          (∑ t ∈ Finset.range R, Real.sqrt (t : ℝ)) + (R : ℝ) * Real.sqrt Δ := by
        calc ∑ t ∈ Finset.range R, Real.sqrt ((t : ℝ) + ((B * C_fn k : ℕ) : ℝ) + 1)
            ≤ ∑ t ∈ Finset.range R, Real.sqrt ((t : ℝ) + Δ) :=
              Finset.sum_le_sum fun t _ => Real.sqrt_le_sqrt (by linarith)
          _ ≤ ∑ t ∈ Finset.range R, (Real.sqrt (t : ℝ) + Real.sqrt Δ) :=
              Finset.sum_le_sum fun t _ => sqrt_add_le_sqrt_add (Nat.cast_nonneg t) (by positivity)
          _ = (∑ t ∈ Finset.range R, Real.sqrt (t : ℝ)) + (R : ℝ) * Real.sqrt Δ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs2 : ((k - R : ℕ) : ℝ) * Real.sqrt ((R : ℝ) + Δ) ≤
          ((k - R : ℕ) : ℝ) * Real.sqrt (R : ℝ) + ((k - R : ℕ) : ℝ) * Real.sqrt Δ := by
        have hΔnn : 0 ≤ Δ := by dsimp only [Δ]; positivity
        have hadd := sqrt_add_le_sqrt_add (Nat.cast_nonneg R) hΔnn
        have := mul_le_mul_of_nonneg_left hadd (Nat.cast_nonneg (k - R))
        linarith
      have hcomb := sum_sqrt_plus_tail_le hRk
      have hRsub : (R : ℝ) + ((k - R : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.cast_sub hRk]; ring
      have hΔk : (k : ℝ) * Real.sqrt Δ ≤ 3 * η * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hsqrtΔ_le hkpos.le
        linarith
      linarith [show (R : ℝ) * Real.sqrt Δ + ((k - R : ℕ) : ℝ) * Real.sqrt Δ = (k : ℝ) * Real.sqrt Δ by
        rw [← add_mul, hRsub]]
    calc (κ / Real.sqrt (Real.log (k : ℝ))) *
          ((∑ t ∈ Finset.range R, Real.sqrt ((t : ℝ) + ((B * C_fn k : ℕ) : ℝ) + 1)) +
            ((k - R : ℕ) : ℝ) * Real.sqrt ((R : ℝ) + Δ))
        ≤ (κ / Real.sqrt (Real.log (k : ℝ))) * ((2 / 3 + 3 * η) * ((k : ℝ) * Real.sqrt (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = κ * (2 / 3 + 3 * η) * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) := by ring
  have hTail_sum_le :
      (∑ R ∈ Finset.range (k + 1),
        (∏ t ∈ Finset.range R, F_big (t + B * C_fn k)) *
        (F_big (R + B * (C_fn k + K_fn k) + B ^ 2)) ^ (k - R)) ≤
      ((k : ℝ) + 1) *
        Real.exp (κ * (2 / 3 + 3 * η) * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by
    calc _ ≤ ∑ _R ∈ Finset.range (k + 1),
            Real.exp (κ * (2 / 3 + 3 * η) * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) :=
          Finset.sum_le_sum hR_term
      _ = ((k : ℝ) + 1) *
            Real.exp (κ * (2 / 3 + 3 * η) * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hB_le_k : (B : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k (M_cut k - 1)
  have hmeta_exp :
      (2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) * (2 : ℝ) ^ B *
        (2 : ℝ) ^ k * ((k : ℝ) + 1) ≤
      Real.exp (η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by
    have hpos : 0 < (2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) *
        (2 : ℝ) ^ B * (2 : ℝ) ^ k * ((k : ℝ) + 1) := by positivity
    rw [← Real.log_le_iff_le_exp hpos]
    have hlog_eq : Real.log ((2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) *
          (2 : ℝ) ^ B * (2 : ℝ) ^ k * ((k : ℝ) + 1)) =
        (k : ℝ) * (Real.log 2 + Real.log 2) +
        (S_max : ℝ) * Real.log (((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B + 1) +
        (B : ℝ) * Real.log 2 + Real.log ((k : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    rw [hlog_eq]
    have hinner_log : Real.log (((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B + 1) ≤
        (B : ℝ) * (2 * Real.log ((k : ℝ) + 1)) + 1 := by
      have hbase_ge1 : (1 : ℝ) ≤ ((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) B]) (by linarith))
      have h1 : ((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B + 1 ≤ 2 * ((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B := by linarith
      have h2 : (B + 1 : ℝ) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Real.log (((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B + 1)
          ≤ Real.log (2 * ((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + (B : ℝ) * Real.log ((B + 1 : ℝ) * ((k : ℝ) + 1)) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        _ ≤ 1 + (B : ℝ) * Real.log (((k : ℝ) + 1) ^ 2) := by
            refine add_le_add hlog2 (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) h2) (Nat.cast_nonneg B))
        _ = (B : ℝ) * (2 * Real.log ((k : ℝ) + 1)) + 1 := by rw [Real.log_pow]; ring
    have hS_term : (S_max : ℝ) * Real.log (((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B + 1) ≤
        ((1 / η ^ 5) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) *
          (((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1)) + 1) := by
      refine mul_le_mul hS_le ?_ (Real.log_nonneg (by
        have : (0 : ℝ) ≤ ((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B := by positivity
        linarith)) (by positivity)
      calc Real.log (((B + 1 : ℝ) * ((k : ℝ) + 1)) ^ B + 1)
          ≤ (B : ℝ) * (2 * Real.log ((k : ℝ) + 1)) + 1 := hinner_log
        _ ≤ ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (2 * Real.log ((k : ℝ) + 1)) + 1 := by
            refine add_le_add (mul_le_mul_of_nonneg_right hB_le ?_) le_rfl
            have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
            linarith [Real.log_nonneg this]
    have hB_term : (B : ℝ) * Real.log 2 ≤
        ((2 / η ^ 3) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hB_le (Real.log_nonneg (by norm_num))
    linarith
  have hFs_pow : F_small ^ k =
      Real.exp (50 * η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by
    dsimp only [F_small]
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Real.sqrt_div hkpos.le]
    ring
  have hpow32 : ((k : ℝ) ^ (3 / 2 : ℝ)) / Real.sqrt (Real.log (k : ℝ)) =
      (k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) := by
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
  have hfinal_const : η + 50 * η + κ * (2 / 3 + 3 * η) ≤ 4 * sTau / 3 + ε := by
    have hκ_exp : κ * (2 / 3 + 3 * η) = (4 / 3) * sTau + η * ((10 + 18 * η) * sTau) := by
      dsimp only [κ]; ring
    rw [hκ_exp]
    have h18 : (10 + 18 * η) * sTau ≤ 15 * sTau :=
      mul_le_mul_of_nonneg_right (by linarith) hsTau_pos.le
    have h18' : η * ((10 + 18 * η) * sTau) ≤ η * (15 * sTau) :=
      mul_le_mul_of_nonneg_left h18 hη0.le
    linarith [hη_eps]
  rw [hpow32]
  calc (volume k : ℝ)
      ≤ (2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) * (2 : ℝ) ^ B *
          (2 * F_small) ^ k *
          (∑ R ∈ Finset.range (k + 1),
            (∏ t ∈ Finset.range R, F_big (t + B * C_fn k)) *
            (F_big (R + B * (C_fn k + K_fn k) + B ^ 2)) ^ (k - R)) := hcount
    _ ≤ (2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) * (2 : ℝ) ^ B *
          ((2 : ℝ) ^ k * F_small ^ k) *
          (((k : ℝ) + 1) *
            Real.exp (κ * (2 / 3 + 3 * η) *
              ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ))))) := by
        rw [mul_pow (2 : ℝ) F_small k]
        refine mul_le_mul_of_nonneg_left hTail_sum_le ?_
        dsimp only [F_small]; positivity
    _ = ((2 : ℝ) ^ k * ((((B + 1 : ℝ) * (k + 1 : ℝ)) ^ B + 1) ^ S_max) * (2 : ℝ) ^ B *
          (2 : ℝ) ^ k * ((k : ℝ) + 1)) * F_small ^ k *
          Real.exp (κ * (2 / 3 + 3 * η) *
            ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by ring
    _ ≤ Real.exp (η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) *
          Real.exp (50 * η * ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) *
          Real.exp (κ * (2 / 3 + 3 * η) *
            ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by
        rw [← hFs_pow]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hmeta_exp (pow_nonneg (Real.exp_pos _).le _)
    _ = Real.exp ((η + 50 * η + κ * (2 / 3 + 3 * η)) *
          ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((4 * sTau / 3 + ε) *
          ((k : ℝ) * Real.sqrt (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfinal_const (by positivity))

/-- **Main BBMST Upper Bound Theorem** (`Erdos1189.erdos_1189.variants.bbmst`). -/
theorem bbmst_main :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (Erdos1189.irreducibleCount k : ℝ) ≤
      Real.exp ((4 * Real.sqrt Erdos1189.bbmstTau / 3 + ε) *
        ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log k))) := by
  intro ε hε
  filter_upwards [volume_bound ε hε] with k hk
  exact le_trans (Nat.cast_le.mpr (candidates_ok k).2.1) hk

end AnalyticBounds

end Erdos1189BBMST
