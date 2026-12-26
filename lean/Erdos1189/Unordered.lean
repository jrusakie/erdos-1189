import Erdos1189.Factorial
/-! A weighted binomial bound. Erase a distinguished representative before
allowing repetitions. No ordering of the chosen row set costs anything. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real 
variable {k n i m r p : ℕ} {u a b d : ℝ}

def subtotal (U : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ R ∈ U.powersetCard n, ∏ i ∈ R, w i

theorem subtotal_step (U : Finset ℕ) (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i) (n : ℕ) :
    (↑(n+1) : ℝ) * subtotal U w (n+1) ≤ (∑ i ∈ U, w i) * subtotal U w n := by
  let S := (U.powersetCard (n+1)).sigma fun R => R
  let T := U ×ˢ (U.powersetCard n)
  let f (z : Σ _ : Finset ℕ, ℕ) := (z.2,z.1.erase z.2)
  let g (z : ℕ × Finset ℕ) := w z.1 * (∏ i ∈ z.2, w i)
  have e : S.image f ⊆ T := by
    intro v m
    obtain ⟨⟨R,i⟩,s,rfl⟩ := mem_image.mp m
    obtain ⟨p,q⟩ := mem_sigma.mp s
    obtain ⟨b,t⟩ := mem_powersetCard.mp p
    exact mem_product.mpr ⟨b q,mem_powersetCard.mpr ⟨(erase_subset i R).trans b,
      by rw [card_erase_of_mem q,t]; omega⟩⟩
  have y : Set.InjOn f (↑S) := by
    rintro ⟨R,i⟩ s ⟨Q,j⟩ t o
    obtain ⟨rfl,z⟩ := Prod.mk.inj o
    have := congrArg (insert i) z
    rw [insert_erase (mem_sigma.mp s).2,insert_erase (mem_sigma.mp t).2] at this
    exact congrArg (fun V => Sigma.mk V i) this
  have v := sum_le_sum_of_subset_of_nonneg (f:=g) e (fun z _ _ =>
    mul_nonneg (h _) (prod_nonneg fun i _ => h i))
  rw [sum_image y] at v
  refine le_trans ?_ (v.trans_eq ?_)
  · unfold S subtotal
    rw [sum_sigma,mul_sum]
    refine sum_le_sum fun R m => ?_
    have t := (mem_powersetCard.mp m).2
    rw [←t,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i p
    exact (mul_prod_erase R w p).symm.le
  · rw [show T = _ from rfl,sum_product,subtotal,sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]

theorem subtotal_bound (U : Finset ℕ) (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i) (n : ℕ) :
    (n.factorial:ℝ) * subtotal U w n ≤ (∑ i ∈ U, w i)^n := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(n+1:ℕ):ℝ),mul_assoc,pow_succ']
    refine (mul_le_mul_of_nonneg_left (subtotal_step U w h n) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih (sum_nonneg fun i _ => h _)


theorem discounted (U : Finset ℕ) (tax : ℕ → ℝ)
    (h : ∑ i ∈ U, exp (-tax i) ≤ exp a) (n : ℕ) :
    ∑ R ∈ U.powersetCard n, exp (-(∑ i ∈ R, tax i)) ≤ exp (n*a - logFac n) := by
  let w (i : ℕ) := exp (-tax i)
  have e := (subtotal_bound U w (fun _ => (exp_pos _).le) n).trans
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ => (exp_pos _).le)) h n)
  have u : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [exp_sub,exp_nat_mul,logFac,exp_log u,le_div_iff₀' u]
  simp only [← sum_neg_distrib,Real.exp_sum]
  exact e

end
end Erdos1189.Refined
