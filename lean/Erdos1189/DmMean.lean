import Erdos1189.DmRows

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Finite averages use the original sample of all rows in [1,x]. -/

def coin (P : Prop) : ℝ := if P then 1 else 0
def avg (x : ℕ) (f : ℕ → ℝ) := (∑ a ∈ Icc 1 x, f a) / x

theorem coin_yes {P : Prop} (h : P) : coin P = 1 := ite_eq_left h
theorem coin_no {P : Prop} (h : ¬P) : coin P = 0 := ite_eq_right h
theorem coin_nn (P : Prop) : 0 ≤ coin P := by unfold coin; split <;> simp
theorem coin_le (P : Prop) : coin P ≤ 1 := by unfold coin; split <;> simp
theorem coin_mono {P Q : Prop} (h : P → Q) : coin P ≤ coin Q := by
  by_cases v : P
  · rw [coin_yes v,coin_yes (h v)]
  rw [coin_no v]; exact coin_nn _

variable {f g : ℕ → ℝ} {ι : Type}

theorem avg_mono (e : ∀ a ∈ Icc 1 x, f a ≤ g a) : avg x f ≤ avg x g :=
  div_le_div_of_nonneg_right (sum_le_sum e) (Nat.cast_nonneg x)

theorem avg_add (x) (f g : ℕ → ℝ) :
    avg x (fun a => f a + g a) = avg x f + avg x g := by
  rw [avg,sum_add_distrib,add_div]; rfl

theorem avg_sub (x) (f g : ℕ → ℝ) :
    avg x (fun a => f a - g a) = avg x f - avg x g := by
  rw [avg,sum_sub_distrib,sub_div]; rfl

theorem avg_const (t : 0 < x) (c : ℝ) : avg x (fun _ => c) = c := by
  rw [avg,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_div_cancel_left₀ _
    (by positivity : (x:ℝ) ≠ 0)]

theorem avg_mul (x) (c : ℝ) (f : ℕ → ℝ) :
    avg x (fun a => c * f a) = c * avg x f := by
  rw [avg,←mul_sum,mul_div_assoc]; rfl

theorem avg_sum (x) (s : Finset ι) (F : ℕ → ι → ℝ) :
    avg x (fun a => ∑ i ∈ s, F a i) = ∑ i ∈ s, avg x (fun a => F a i) := by
  rw [avg,sum_comm,Finset.sum_div]; rfl

theorem avg_coin (x : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    avg x (fun a => coin (P a)) = (((Icc 1 x).filter P).card:ℝ) / x := by
  have g : (fun a => coin (P a)) = (fun a => if P a then (1:ℝ) else 0) := by
    funext a
    split
    next t => exact coin_yes t
    next t => exact coin_no t
  rw [g,avg,sum_boole]

theorem avg_hits (t : 0 < n) (y : 0 < x) (v : BandSet) :
    avg x (fun a => coin (Hits n a v)) ≤ price n v := by
  rw [avg_coin,div_le_iff₀ (by positivity),mul_comm]
  exact rows_le t v x

theorem avg_divisor (w : 0 < x) (p : ℕ) :
    avg x (fun a => coin (p ∣ a)) ≤ (p:ℝ)⁻¹ := by
  rw [avg_coin,div_le_iff₀ (by positivity),mul_comm]
  exact multiples_le x p

theorem avg_divisor_ge (w : 0 < x) (u : 0 < p) :
    (p:ℝ)⁻¹ - (x:ℝ)⁻¹ ≤ avg x (fun a => coin (p ∣ a)) := by
  rw [avg_coin,le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity),mul_comm]
  exact multiples_ge x u

theorem avg_one (t : 0 < n) (y : 0 < x) (i : ℕ) :
    avg x (fun a => coin (Hit n a i)) ≤ fee n i := by
  simpa [Hits,price] using avg_hits t y {i}

end
end Erdos1189.Dense.GridMass
