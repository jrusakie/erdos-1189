import Erdos1189.ExponentMap
import Erdos1189.ChooseLower
/-! A telescoping allowance controls the entire early segment.
The prefix efficiency lower bound controls the cost before the stock
of possible multipliers reaches k squared. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
open Count1189 (Path Many fresh_count finiteCounts)
variable {p t s k n j i : ℕ} {a b d : ℝ}
variable {P : ℕ} {x y : ℝ} {M : Finset ℕ}
def entry (z : Item) := weight z * Real.log ((z.2:ℝ)+1) + stir (fee z)
def penalty (z : Item) := entry z + weight z * worth z / 2

def buffer (k : ℕ) (u : ℝ) :=
  2 * Real.log k * radius k * min u (4 * Real.log k)

def debit (k : ℕ) (z : Item) (u : ℝ) :=
  1 + Real.log k + weight z * (2/k) + (buffer k (u + worth z) - buffer k u)

theorem buffer_nonneg (h : 0 < k) {u : ℝ} (f : 0 ≤ u) : 0 ≤ buffer k u := by
  have p := radius_pos h
  have l := Real.log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ k)
  unfold buffer
  positivity

theorem buffer_mono (h : 0 < k) {u v : ℝ} (s : u ≤ v) : buffer k u ≤ buffer k v := by
  have p := radius_pos h
  have l := Real.log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ k)
  exact mul_le_mul_of_nonneg_left (min_le_min s le_rfl) (by positivity)

theorem ratio_from (h : 0 < k) (t : i ≤ span k) :
    weight (greedy k i) ≤ radius k * worth (greedy k i) := by
  apply (high_exp (greedy_prime h t) (radius_pos h)).mp
  rw [rev_radius]
  exact dominates h t

theorem buffer_gain (_h : 0 < k) (l : 1 ≤ Real.log k) {z : Item}
    (t : weight z ≤ radius k * worth z) {u : ℝ} (p : u ≤ 3 * Real.log k) :
    weight z * (2 * Real.log k) ≤ buffer k (u + worth z) - buffer k u := by
  have v := worth_le z
  rw [buffer,buffer,min_eq_left (by linarith : u + worth z ≤ 4 * Real.log k),
    min_eq_left (by linarith : u ≤ 4 * Real.log k)]
  linarith only [mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ 2 * Real.log k)]

theorem charge_choose {H : ℕ} (u : ℝ) (h : 0 < k) (l : 1 ≤ Real.log k)
    {z : Item} (m : z ∈ tags k) (t : weight z ≤ radius k * worth z)
    (b : fee z ≤ H) (p : u = Real.log ((z.2:ℝ)+1) + Real.log H) :
    weight z * u - entry z - debit k z u ≤ Real.log (↑(H.choose (fee z))) := by
  obtain ⟨q,f,j⟩ := mem_tags.mp m
  have w := weight_pos q
  have e : 0 < fee z := Nat.sub_pos_of_lt q.one_lt
  have g : (0:ℝ) < H := Nat.cast_pos.mpr (e.trans_le b)
  have nf := Real.log_le_log w (show weight z ≤ k by unfold weight; exact_mod_cast f)
  have y : 0 ≤ weight z * (2/k) := by positivity
  have a : logFac (fee z) ≤ stir (fee z) + (1+Real.log k) := by
    change Real.log (↑(fee z)) ≤ _ at nf
    linarith only [(factorial_cost (fee z)).2,nf]
  have r : 0 ≤ buffer k (u + worth z) - buffer k u :=
    sub_nonneg.mpr (buffer_mono h (le_add_of_nonneg_right (tauTerm_pos _).le))
  have L : weight z * u - entry z = weight z * Real.log H - stir (fee z) := by
    rw [entry,p]
    ring
  rw [L,debit]
  rcases le_total (k^2) H with x|x
  · have c := large_choose h f x
    change weight z * Real.log H - logFac (fee z) - weight z * (2/k) ≤ _ at c
    linarith only [a,r,c]
  have i : Real.log H ≤ 2 * Real.log k := by
    have d := Real.log_le_log g (show (H:ℝ) ≤ (k:ℝ)^2 by exact_mod_cast x)
    rwa [Real.log_pow,Nat.cast_ofNat] at d
  have zf : Real.log ((z.2:ℝ)+1) ≤ Real.log k :=
    Real.log_le_log (by positivity) (by exact_mod_cast j)
  have u3 := buffer_gain h l t (by linarith : u ≤ 3 * Real.log k)
  have ok : 0 ≤ Real.log (↑(H.choose (fee z))) :=
    Real.log_nonneg (by exact_mod_cast Nat.choose_pos b)
  linarith only [mul_le_mul_of_nonneg_left i w.le,u3,ok,y,a,logFac_pos (fee z)]

end
end Erdos1189.Refined
