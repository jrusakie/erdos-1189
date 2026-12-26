import Erdos1189.DmAbel

/-! Mertens' estimate on moving intervals of primes. -/
namespace Erdos1189.Dense
open Finset Filter Real Topology
open scoped Classical
noncomputable section

def slice (m n : ℕ) := (Ioc m n).filter Nat.Prime
def sliceSum (m n : ℕ) := ∑ p ∈ slice m n, (p:ℝ)⁻¹

variable {m n : ℕ}

theorem slice_eq (m n : ℕ) : slice m n = Nat.primesLE n \ Nat.primesLE m := by
  ext p
  rw [slice,mem_filter,mem_Ioc,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  grind

theorem sliceSum_eq (t : m ≤ n) : sliceSum m n = inverses n - inverses m := by
  rw [sliceSum,slice_eq,inverses,inverses,eq_sub_iff_add_eq]
  exact sum_sdiff (Nat.primesLE_mono t)

theorem sliceSum_mono {a b : ℕ} (u : a ≤ m) (v : n ≤ b) :
    sliceSum m n ≤ sliceSum a b := by
  have s : slice m n ⊆ slice a b := by
    intro x h
    obtain ⟨i,p⟩ := mem_filter.mp h
    obtain ⟨j,l⟩ := mem_Ioc.mp i
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨u.trans_lt j,l.trans v⟩,p⟩
  exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by positivity

theorem slice_limit {f g : ℕ → ℕ} {a : ℝ} (p : a ≠ 0) (t : Tendsto f atTop atTop)
    (le : ∀ᶠ n in atTop, f n ≤ g n)
    (q : Tendsto (fun n => log (g n) / log (f n)) atTop (𝓝 a)) :
    Tendsto (fun n => sliceSum (f n) (g n)) atTop (𝓝 (log a)) := by
  have v := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp t
  have x := ((tendsto_log_atTop.comp v).inv_tendsto_atTop.const_mul 41).add v.inv_tendsto_atTop
  simp only [mul_zero,add_zero,Pi.inv_apply,Function.comp_apply] at x
  have z := (q.log p).sub x
  have y := (q.log p).add x
  rw [sub_zero] at z
  rw [add_zero] at y
  have e : ∀ᶠ n in atTop,
      |sliceSum (f n) (g n) - log (log (g n) / log (f n))| ≤
        41 * (log (f n))⁻¹ + (f n:ℝ)⁻¹ := by
    filter_upwards [le,t.eventually (eventually_gt_atTop 1)] with n r h
    have j : 0 < log (f n) := log_pos (by exact_mod_cast h)
    have l : 0 < log (g n) := log_pos (by exact_mod_cast h.trans_le r)
    rw [sliceSum_eq r,log_div l.ne' j.ne']
    exact inverse_error h r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' z y ?_ ?_
  · filter_upwards [e] with n r
    linarith only [(abs_le.mp r).1]
  · filter_upwards [e] with n r
    linarith only [(abs_le.mp r).2]

theorem power_top (i : ℕ) (hi : 0 < i) : Tendsto (fun n : ℕ => n^i) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with n p
  exact le_self_pow₀ p hi.ne'

theorem power_le {a b : ℕ} (t : a ≤ b) : ∀ᶠ n : ℕ in atTop, n^a ≤ n^b := by
  filter_upwards [eventually_ge_atTop 1] with n p
  exact pow_le_pow_right₀ p t

theorem band_limit (i : ℕ) (hi : 0 < i) :
    Tendsto (fun n : ℕ => ∑ p ∈ band n i, (p:ℝ)⁻¹) atTop (𝓝 (mass i)) := by
  refine slice_limit (by positivity : ((i:ℝ)+1)/i ≠ 0) (power_top i hi)
    (power_le (Nat.le_succ i)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 1] with n p
  have l := log_pos (by exact_mod_cast p : (1:ℝ)<n)
  simp only [Nat.cast_pow,log_pow,Nat.cast_succ]
  field_simp

end
end Erdos1189.Dense
