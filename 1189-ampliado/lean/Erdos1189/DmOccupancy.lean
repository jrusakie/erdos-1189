import Erdos1189.DmOverlap

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Bounds for the occupied grid. The first is an exponential moment
bound on cardinality. The second controls the missing log mass. -/
variable {G : BandSet}

def grid (B D : ℕ) := Ico B (600*D)
def edge (D : ℕ) := 600*D + 200
def score (v : BandSet) : ℕ := ∑ i ∈ v, i
def occupied (G : BandSet) (n a : ℕ) := G.filter (Hit n a)

theorem occupied_iff : i ∈ occupied G n a ↔ i ∈ G ∧ Hit n a i := mem_filter
theorem occupied_sub (G : BandSet) (n a : ℕ) : occupied G n a ⊆ G := filter_subset _ _
theorem occupied_hits (G : BandSet) (n a : ℕ) : Hits n a (occupied G n a) :=
  fun _ m => (occupied_iff.mp m).2

theorem score_bound (t : 1 < n) (p : a ∈ Icc 1 (n^(600*D))) (G : BandSet) :
    score (occupied G n a) ≤ 600*D := by
  obtain ⟨q,f⟩ := mem_Icc.mp p
  have g := (hit_floor (Nat.zero_lt_of_lt t) (occupied_hits G n a) q).trans f
  exact (pow_le_pow_iff_right₀ t).mp g

theorem occupied_mgf (G : BandSet) (n a : ℕ) :
    (11/10:ℝ)^(occupied G n a).card ≤
      ∑ v ∈ G.powerset, (1/10:ℝ)^v.card * coin (Hits n a v) := by
  have t := powerset_mono.mpr (occupied_sub G n a)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg t (fun v _ _ =>
    mul_nonneg (by positivity) (coin_nn _)))
  rw [show (11/10:ℝ) = 1 + 1/10 by norm_num,←prod_const,prod_one_add]
  refine sum_le_sum fun v h => ?_
  have e : Hits n a v := fun i m => occupied_hits G n a i (mem_powerset.mp h m)
  rw [prod_const,coin_yes e,mul_one]

theorem avg_mgf (t : 0 < n) (y : 0 < x) (G : BandSet) :
    avg x (fun a => (11/10:ℝ)^(occupied G n a).card) ≤
      exp (∑ i ∈ G, (1/10:ℝ) * fee n i) := by
  refine (avg_mono (fun a _ => occupied_mgf G n a)).trans
    (le_trans ?_ (prod_one_add_le_exp_sum G (fun i => mul_nonneg (by norm_num) (fee_nn n i))))
  rw [avg_sum,prod_one_add]
  refine sum_le_sum fun v _ => ?_
  rw [avg_mul,prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_left (avg_hits t y v) (by positivity)

theorem avg_tall (t : 0 < n) (y : 0 < x) (G : BandSet) (K : ℕ) :
    avg x (fun a => coin (K < (occupied G n a).card)) ≤
      ((11/10:ℝ)^K)⁻¹ * exp (∑ i ∈ G, (1/10:ℝ) * fee n i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_mgf t y G) (by positivity))
  rw [←avg_mul]
  refine avg_mono fun a _ => ?_
  by_cases e : K < (occupied G n a).card
  · rw [coin_yes e,←div_eq_inv_mul,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) e.le
  rw [coin_no e]
  positivity

theorem score_real (G : BandSet) (n a : ℕ) :
    (score (occupied G n a):ℝ) = ∑ i ∈ G, (i:ℝ) * coin (Hit n a i) := by
  rw [score,occupied,Nat.cast_sum,sum_filter]
  exact sum_congr rfl fun i _ => by simp [coin]

theorem avg_missing (y : 0 < x) (n D : ℕ) (G : BandSet) :
    avg x (fun a => (edge D:ℝ) - (score (occupied G n a):ℝ)) ≤
      (edge D:ℝ) - ∑ i ∈ G, (i:ℝ) * lower n x i := by
  simp_rw [score_real]
  rw [avg_sub,avg_const y,avg_sum]
  refine sub_le_sub le_rfl (sum_le_sum fun i _ => ?_)
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (avg_one_lower y n i) (Nat.cast_nonneg _)

end
end Erdos1189.Dense.GridMass
