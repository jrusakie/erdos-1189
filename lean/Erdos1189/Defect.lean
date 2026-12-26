import Erdos1189.PeriodScale
import Erdos1189.Linear

/-! No asymptotic minimum can have bounded defect, or even have a
fixed fraction of its rows paid for by a full digit budget.
The same obstruction applies to removing one layer after another
with p-1 distinct arithmetic labels per removed level. -/
namespace Erdos1189.Grid
open Finset Filter
variable {U A : Mask} {k x p a L : ℕ}

theorem uniform_cost (C D : ℕ) (cp : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, (∀ p ∈ L.primeFactors,
    p^(L.factorization p+1) ≤ C*k) → D * cost L < k := by
  obtain ⟨t,h⟩ := eventually_atTop.1 low_cost
  filter_upwards [eventually_ge_atTop t,
    eventually_ge_atTop (32^(4096*C*D+1))] with k kt kl
  intro L v
  have up := Nat.le_mul_of_pos_left k cp
  have le := h _ (kt.trans up) L v
  have price : 4096*C*D < Nat.log 32 (C*k) :=
    Nat.le_log_of_pow_le (by decide) (kl.trans up)
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Nat.log 32 (C*k)))
  calc
    _ ≤ D * (4096*(C*k)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ le
    _ = k * (4096*C*D) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left price kp

theorem removal_limit (C D : ℕ) (cp : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, (∀ p ∈ L.primeFactors,
    p^L.factorization p * (p-1) ≤ C*k) → D * cost L < k := by
  filter_upwards [uniform_cost (2*C) D (by omega)] with k h
  intro L bound
  apply h
  intro p hp
  have le := (Nat.mem_primeFactors.mp hp).1.two_le
  rw [pow_succ,mul_assoc]
  refine (Nat.mul_le_mul_left _ (show p ≤ 2*(p-1) by omega)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (bound _ hp)

theorem minimizer_defect (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ S : Mask, IsIrreducibleCoveringSet S → S.card = k →
      ∀ m : ℕ, IsGreatest (S : Set ℕ) m → IsLeast (largestModulus k) m →
        D * cost (period S) < k := by
  obtain ⟨C,c⟩ := least_linear
  filter_upwards [uniform_cost (C+1) D (by omega),eventually_ge_atTop 5] with k h t
  intro S i _ m g l
  obtain ⟨b,v,_,hi⟩ := c k t
  apply h
  intro p hp
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  exact power_bound i pr (pr.factorization_pos_of_dvd ne dv)
    (Nat.ordProj_dvd (period S) p) (fun d hd => (g.2 hd).trans
      ((l.2 v.1).trans (hi.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)))))

def capped (x : ℕ) :=
  (pool x).filter fun d => ∀ p ∈ d.primeFactors, p^(d.factorization p + 1) ≤ x

theorem cap_mem (h : IsIrreducibleCoveringSet A) (b : ∀ a ∈ A, a ≤ x) : A ⊆ capped x := by
  intro d m
  refine mem_filter.mpr ⟨pool_mem h b m,?_⟩
  intro p hp
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  exact power_bound h pr (pr.factorization_pos_of_dvd ne dv)
    ((Nat.ordProj_dvd d p).trans (divides_period m)) b

theorem whole_cost (C D : ℕ) (cp : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ x ≤ C*k, ∀ U ⊆ capped x, D * cost (period U) < k := by
  filter_upwards [uniform_cost C D cp] with k h
  intro x b U s
  apply h
  intro p hp
  have v (a) (m : a ∈ U) : 1 < a :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp (s m)).1).1).1
  obtain ⟨d,m,t,e⟩ := power_witness v hp
  rw [e]
  exact ((mem_filter.mp (s m)).2 p t).trans b

end Erdos1189.Grid
