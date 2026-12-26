import Erdos1189.DaLayout
import Erdos1189.DmSupply
import Mathlib.Tactic.FieldSimp

/-! Uniform rounding bounds for each band. No positivity assumption on
the size of the selected prime set is needed. -/
namespace Erdos1189.Dense
open Finset Filter Topology
open scoped Classical
noncomputable section

def ratio (b : ℕ) : ℝ := 1 - 1/(b:ℝ)

namespace Dl
variable {n u b i p D : ℕ} {S v : Scope}

theorem floor_bounds (n u : ℕ) (hb : 2 ≤ b) (hp : 0 < p) :
    (units n b u p : ℝ) ≤ ratio b * (p:ℝ)⁻¹ * (n:ℝ)^u ∧
    ratio b * (p:ℝ)⁻¹ * (n:ℝ)^u ≤ (units n b u p : ℝ) + b := by
  have pos : 0 < b*p := Nat.mul_pos (by omega) hp
  have low : units n b u p * (b*p) ≤ (b-1)*n^u := by
    rw [mul_left_comm]
    exact units_bound ..
  have high : (b-1)*n^u ≤ (units n b u p + b)*(b*p) := by
    have le : n^u ≤ b*p*(n^u/(b*p)) + b*p := by
      have := Nat.mod_add_div (n^u) (b*p)
      have := Nat.mod_lt (n^u) pos
      omega
    calc
      _ ≤ (b-1)*(b*p*(n^u/(b*p)) + b*p) := Nat.mul_le_mul_left _ le
      _ = (units n b u p + (b-1))*(b*p) := by unfold units; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.sub_le b 1) _)
  have e : ratio b * (p:ℝ)⁻¹ * (n:ℝ)^u =
      (((b-1)*n^u : ℕ):ℝ) / (↑(b*p : ℕ):ℝ) := by
    rw [ratio,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one,Nat.cast_mul]
    have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    field_simp
  have denom : (0:ℝ) < (↑(b*p : ℕ):ℝ) := by exact_mod_cast pos
  rw [e,le_div_iff₀ denom,div_le_iff₀ denom]
  exact ⟨by exact_mod_cast low,by exact_mod_cast high⟩

theorem error_small (b : ℕ) (sub : S ⊆ band n i) (hn : 2 ≤ n) (hu : i+2 ≤ u) :
    (S.card:ℝ)*b ≤ ((b:ℝ)*(n:ℝ)⁻¹) * (n:ℝ)^u := by
  have positive : 0 < n := by omega
  have sz : S.card ≤ n^(i+1) := by
    refine (card_le_card sub).trans ((card_filter_le _ _).trans ?_)
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  have bound : S.card*n ≤ n^u := by
    apply (Nat.mul_le_mul_right _ sz).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right positive hu
  have cmp : (S.card:ℝ)*n ≤ (n:ℝ)^u := by exact_mod_cast bound
  rw [mul_comm (S.card:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact cmp

theorem cap_bounds (sub : S ⊆ band n i) (hn : 2 ≤ n) (hb : 2 ≤ b)
    (hu : i+2 ≤ splitExp D v i) :
    ratio b * (∑ p ∈ S, (p:ℝ)⁻¹) - (b:ℝ) * (n:ℝ)⁻¹ ≤
      ((∑ p ∈ S, cap n D b v p : ℕ):ℝ)/(n:ℝ)^(splitExp D v i) ∧
    ((∑ p ∈ S, cap n D b v p : ℕ):ℝ)/(n:ℝ)^(splitExp D v i) ≤
      ratio b * (∑ p ∈ S, (p:ℝ)⁻¹) := by
  let u := splitExp D v i
  have e (p : ℕ) (hp : p ∈ S) :
      (cap n D b v p:ℝ) ≤ ratio b * (p:ℝ)⁻¹ * (n:ℝ)^u ∧
      ratio b * (p:ℝ)⁻¹ * (n:ℝ)^u ≤ (cap n D b v p:ℝ) + b := by
    rw [cap,band_index hn (sub hp)]
    exact floor_bounds _ _ hb (mem_band.mp (sub hp)).2.pos
  have np : 0 < n := by omega
  have pos : 0 < (n:ℝ)^(splitExp D v i) := by positivity
  rw [le_div_iff₀ pos,div_le_iff₀ pos,Nat.cast_sum,sub_mul,mul_sum,sum_mul]
  constructor
  · rw [sub_le_iff_le_add]
    refine (sum_le_sum (fun p hp => (e p hp).2)).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (error_small b sub hn hu)
  exact sum_le_sum (fun p hp => (e p hp).1)

end Dl
end
end Erdos1189.Dense
