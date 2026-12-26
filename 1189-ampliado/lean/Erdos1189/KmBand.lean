import Erdos1189.KmScale
import Erdos1189.DaRoom

/-! Relative errors for one full band and for the integer rounding of an axis. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Early
open scoped Classical
noncomputable section

variable {d n i : ℕ}

theorem D_large : ∀ᶠ u in atTop, 100000 ≤ D u := by
  filter_upwards [eventually_ge_atTop (100000:ℕ)] with u t
  have v : 0 < 9^(s u) := by positivity
  calc
    _ ≤ s u := by unfold s; omega
    _ ≤ 2^(s u) := Nat.lt_two_pow_self.le
    _ ≤ B u := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ v

namespace Large

theorem mass_low (hi : 0 < i) (t : i ≤ 300*d) :
    (301*(d:ℝ))⁻¹ ≤ mass i := by
  have e : (i:ℝ)+1 ≤ 301*d := by exact_mod_cast (show i+1 ≤ 301*d by omega)
  exact (inv_anti₀ (by positivity) e).trans (GridMass.mass_bounds hi).1

variable (h : Large d n)
include h

theorem npos : 0 < n := lt_of_lt_of_le (by decide) h.nlarge

theorem cap_error (hi : 0 < i) (t : i ≤ 300*d) :
    ((d^3:ℕ):ℝ) * (n:ℝ)⁻¹ ≤ delta d * mass i := by
  have := h.rpos
  have := h.npos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_low hi t) (delta_nn _))
  rw [Nat.cast_pow,delta,←mul_inv,←div_eq_mul_inv,←one_div,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [h.cast_bound]

theorem band_error (hi : 0 < i) (t : i ≤ 300*d) :
    |total (band n i) - mass i| ≤ delta d * mass i := by
  have p := power_error h.nlarge hi (Nat.le_succ i)
  rw [Nat.cast_succ] at p
  have v : 0 < log n := log_pos (by exact_mod_cast (show 1<n from h.nlarge))
  have w : log n ≤ log ((n^i:ℕ):ℝ) :=
    log_le_log (by have := h.npos; positivity) (Nat.cast_le.mpr (Nat.le_self_pow hi.ne' n))
  have := h.rpos
  refine p.trans ((mul_le_mul_of_nonneg_left (inv_anti₀ v w) (by norm_num)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_low hi t) (delta_nn _))
  rw [delta,←mul_inv,←div_eq_mul_inv,←one_div,div_le_div_iff₀ v (by positivity)]
  linarith only [h.log_bound,show 0 ≤ (d:ℝ)^4 by positivity]

theorem full (hi : 0 < i) (t : i ≤ 300*d) :
    (1-delta d) * mass i ≤ total (band n i) ∧
    total (band n i) ≤ (1+delta d)*mass i := by
  obtain ⟨l,r⟩ := abs_le.mp (h.band_error hi t)
  constructor <;> linarith only [l,r]

theorem ample (hi : 0 < i) (t : i ≤ 300*d) :
    4*(n:ℝ)⁻¹ < (1-4*delta d)*mass i := by
  have q : 4 ≤ d^3 :=
    (show 4 ≤ d from le_trans (by decide) h.ge).trans (Nat.le_self_pow (by decide) _)
  have w := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ ((d^3:ℕ):ℝ) by exact_mod_cast q)
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  refine (w.trans (h.cap_error hi t)).trans_lt (mul_lt_mul_of_pos_right ?_ (mass_positive hi))
  linarith only [h.delta_small]

theorem band_many (hi : 0 < i) (t : i ≤ 300*d) :
    n^(i-1) ≤ (band n i).card := by
  have a : total (band n i) * (n:ℝ)^i ≤ ((band n i).card:ℝ) := by
    rw [total,sum_mul,show ((band n i).card:ℝ) = ∑ _p ∈ band n i, (1:ℝ) by simp]
    refine sum_le_sum fun p e => ?_
    have l := (GridMass.band_mem.mp e).1.1
    rw [←div_eq_inv_mul]
    exact div_le_one_of_le₀ (by exact_mod_cast l.le) (by positivity)
  have b : (1-4*delta d)*mass i ≤ total (band n i) := by
    refine le_trans ?_ (h.full hi t).1
    exact mul_le_mul_of_nonneg_right (by linarith only [delta_nn d]) (mass_positive hi).le
  have := h.npos
  have w := axis_room hi h.npos ((h.ample hi t).trans_le
    (b.trans ((le_div_iff₀ (by positivity)).mpr a)))
  omega

end Large

theorem band_card : ∀ᶠ u in atTop, ∀ n : ℕ, floorN u ≤ n →
    ∀ i : ℕ, 1 ≤ i → i ≤ 300*D u → n^(i-1) ≤ (band n i).card := by
  filter_upwards [D_large] with u hu
  intro n hn i hi t
  exact (show Large (D u) n from ⟨hu,hn⟩).band_many hi t

end
end Erdos1189.Dense.Km
