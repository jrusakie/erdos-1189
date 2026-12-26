import Erdos1189.KlSieve
import Erdos1189.KlScale
import Erdos1189.KmMass

/-! Long batches for two independent readings. The interval bounds
are uniform in D, and no product of all the primes must fit below H. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

def batch (D a b : ℕ) := slice (2^(D^a)) (2^(D^b))

theorem mem_batch {a b : ℕ} : p ∈ batch D a b ↔
    (2^(D^a) < p ∧ p ≤ 2^(D^b)) ∧ Nat.Prime p := by
  simp only [batch,slice,mem_filter,mem_Ioc]

theorem batch_mass {a b : ℕ} (h : a+10 ≤ b) (hb : b ≤ 100)
    (dp : 0 < D) (lg : 84 ≤ log D) :
    5 * log D ≤ ∑ p ∈ batch D a b, (p:ℝ)⁻¹ ∧
    (∑ p ∈ batch D a b, (p:ℝ)⁻¹) ≤ 101 * log D := by
  have t := Km.power_error (n:=2) (by decide)
    (show 0 < D^a from pow_pos dp _) (Nat.pow_le_pow_right dp (show a ≤ b by omega))
  have floor := Km.log_floor (le_refl (2^(D^a)))
  have ge : (1:ℝ) ≤ ↑(D^a : ℕ) := by exact_mod_cast Nat.one_le_pow a D dp
  have inv := inv_anti₀ (by norm_num : (0:ℝ) < 1/2)
    ((div_le_div_of_nonneg_right ge (by positivity)).trans floor)
  have bd : 42 * (log ((2^(D^a):ℕ):ℝ))⁻¹ ≤ 84 := by linarith
  have e : log ((↑(D^b : ℕ):ℝ)/↑(D^a : ℕ)) = ((b:ℝ)-a)*log D := by
    rw [log_div (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,
      log_pow,log_pow,sub_mul]
  rw [e] at t
  have lo : (10:ℝ) ≤ b - (a:ℝ) := le_sub_iff_add_le.mpr
    (by exact_mod_cast (show 10+a ≤ b by omega))
  have hi : (b:ℝ)-a ≤ 100 := (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hb)
  have nz : 0 ≤ log D := by linarith
  obtain ⟨neg,pos⟩ := abs_le.mp (t.trans bd)
  change 5 * log D ≤ sliceSum _ _ ∧ sliceSum _ _ ≤ 101 * log D
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lo nz,lg,neg]
  · linarith only [mul_le_mul_of_nonneg_right hi nz,lg,pos]

theorem batch_rate {u : ℝ} (low : 5 * log D ≤ u) (high : u ≤ 101 * log D)
    (dp : 0 < D) (wide : D^207 ≤ 2^D) :
    exp (-u) + exp (2*u) / (2:ℝ)^D ≤ 2/(D:ℝ)^5 := by
  have h (r : ℕ) : exp ((r:ℝ)*log D) = (D:ℝ)^r := by
    rw [←log_pow,exp_log (by positivity)]
  have l : exp (-u) ≤ 1/(D:ℝ)^5 := by
    rw [exp_neg,one_div,←h 5]
    exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr (by norm_num; exact low))
  have r : exp (2*u) / (2:ℝ)^D ≤ 1/(D:ℝ)^5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (show 2*u ≤ (↑(202:ℕ):ℝ)*log D by norm_num; linarith)) (by positivity)) ?_
    rw [h,←pow_add]
    exact_mod_cast wide
  rw [show (2:ℝ) = 1+1 from by norm_num,add_div]
  linarith

theorem batch_omit {a b : ℕ} (h : a+10 ≤ b) (hb : b ≤ 100) :
    ∀ᶠ D : ℕ in atTop, ∀ H : ℕ, 2^(D^1000) ≤ H →
      ((avoiding (batch D a b) H).card:ℝ) ≤ 2/(D:ℝ)^5 * H := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10, poly_exp 1 207,
    ht.eventually (eventually_ge_atTop 84)] with D dp wide lg
  intro H hh
  have pos : 0 < D := by omega
  have upper : ∀ p ∈ batch D a b, p ≤ 2^(D^200) := fun p hp =>
    (mem_batch.mp hp).1.2.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right pos (by omega)))
  obtain ⟨lo,hi⟩ := batch_mass h hb pos lg
  rw [one_mul] at wide
  exact (avoiding_bound (fun p hp => (mem_batch.mp hp).2) upper
    (by positivity) (height_sieve dp hh)).trans
      (mul_le_mul_of_nonneg_right (batch_rate lo hi pos wide) (by positivity))

end
end Erdos1189.Dense.Kl
