import Erdos1189.DualCorners
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
/-! A pattern records a nonzero weight only on the chosen subset. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase

def trace (a : ℕ → ℕ) (T : Finset ℕ) : Index := ∑ i ∈ T, step i (a i)

theorem weight_at (a : ℕ → ℕ) (T : Finset ℕ) (j : ℕ) :
    trace a T j = if j ∈ T then a j else 0 := by
  rw [trace,Finsupp.finsetSum_apply]
  by_cases e : j ∈ T
  · rw [sum_eq_single_of_mem j e (fun i _ h => step_off h),ite_eq_left e,step_at]
  rw [sum_eq_zero (fun i h => step_off (show i ≠ j from fun y => e (y ▸ h))),ite_eq_right e]

theorem trace_support (q : ∀ i ∈ T, 0 < a i) : (trace a T).support = T := by
  ext i
  rw [Finsupp.mem_support_iff,weight_at]
  by_cases h : i ∈ T
  · simp [h,(q _ h).ne']
  simp [h]

theorem trace_load (L : ℕ) (a : ℕ → ℕ) (T : Finset ℕ) :
    load L (trace a T) = ∑ i ∈ T, a i * (L/i) := by
  induction T using Finset.induction_on with
  | empty => simp [trace,load_zero]
  | @insert i T h ih =>
    rw [trace,sum_insert h,load_add,←trace,ih,sum_insert h,load,step,
      Finsupp.sum_single_index (zero_mul _)]

theorem far_sum (d : u.Nodup) (f : Index → ℚ) (a : ℕ → ℕ) (b : Index) :
    far f a u b =
      ∑ T ∈ u.toFinset.powerset, (∏ i ∈ T, flip (a i)) * f (b + trace a T) := by
  induction u generalizing b with
  | nil => simp [far,trace]
  | cons i u ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp d
    have m : i ∉ u.toFinset := by simpa using n
    rw [far,List.toFinset_cons,sum_powerset_insert m,ih t,ih t,mul_sum]
    congr 1
    apply sum_congr rfl
    intro T h
    have e : i ∉ T := fun v => m (mem_powerset.mp h v)
    rw [prod_insert e,trace,trace,sum_insert e,mul_assoc,add_assoc]

def sign (b : Index) := ∏ i ∈ b.support, flip (b i)

theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_trace (q : ∀ i ∈ T, 0 < a i) :
    sign (trace a T) = ∏ i ∈ T, flip (a i) := by
  rw [sign,trace_support q]
  exact prod_congr rfl fun i h => by rw [weight_at,ite_eq_left h]

theorem sign_sq (b : Index) : sign b * sign b = 1 := by
  rw [sign,←prod_mul_distrib]
  simp [flip_twice]
end
end Erdos1189.Pattern
