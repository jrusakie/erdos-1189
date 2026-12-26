import Erdos1189.KlScale
import Erdos1189.DlMarkers
import Mathlib.Algebra.BigOperators.Intervals

/-! Quantitative versions of the two discarded sets in DlSquare. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

open Dl
variable {K : ℕ}

theorem short (kp : 0 < K) (hn : K^2 ≤ n) (H : ℕ) :
    ((Dl.misses (Short K n) H).card : ℝ) ≤ 1/(K:ℝ) * H := by
  have pos : 0 < n := (pow_pos kp _).trans_le hn
  let f (p : ℕ) := p^(Nat.log p n + 1)
  have bd : (∑ p ∈ Nat.primesLE K, 1/(f p : ℝ)) ≤ 1/(K:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ Nat.primesLE K, 1/(n:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have h : n < f p := Nat.lt_pow_succ_log_self (Nat.mem_primesLE.mp hp).2.one_lt _
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.le)
      _ ≤ 1/(K:ℝ) := by
        rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
          one_mul]
        have c : (Nat.primesLE K).card ≤ K := by
          have sub : Nat.primesLE K ⊆ Icc 1 K := fun p hp =>
            mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
          simpa using card_le_card sub
        exact_mod_cast (Nat.mul_le_mul_right K c).trans ((pow_two K).symm.le.trans hn)
  refine (union_bound (S:=Nat.primesLE K) (f:=f) ?_).trans
    (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg _))
  intro t ht _ h
  unfold Short at h
  push Not at h
  obtain ⟨p,hp,le,gt⟩ := h
  exact ⟨p,Nat.mem_primesLE.mpr ⟨le,hp⟩,
    (hp.pow_dvd_iff_le_factorization ht.ne').mpr (Nat.log_lt_of_lt_pow (Nat.ne_of_gt pos) gt)⟩

theorem tail_recip (kp : 0 < K) (h : K ≤ H) :
    (∑ p ∈ Ioc K H, 1/(↑(p^2 : ℕ) : ℝ)) + 1/(H:ℝ) ≤ 1/(K:ℝ) := by
  induction H, h using Nat.le_induction with
  | base => simp
  | succ H h ih =>
    have pos := kp.trans_le h
    have e : 1/(↑((H+1)^2 : ℕ) : ℝ) + 1/((H:ℝ)+1) ≤ 1/(H:ℝ) := by
      push_cast
      field_simp
      linarith
    rw [sum_Ioc_succ_top h, Nat.cast_add,Nat.cast_one]
    linarith

theorem thin (kp : 0 < K) (H : ℕ) :
    ((Dl.misses (Thin K) H).card : ℝ) ≤ 1/(K:ℝ) * H := by
  have bd : (∑ p ∈ Ioc K H, 1/(↑(p^2 : ℕ) : ℝ)) ≤ 1/(K:ℝ) := by
    rcases le_total K H with h|h
    · exact (le_add_of_nonneg_right (by positivity)).trans (tail_recip kp h)
    rw [Ioc_eq_empty_of_le h, sum_empty]
    positivity
  refine (union_bound (S:=Ioc K H) (f:=fun p => p^2) ?_).trans
    (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg _))
  intro t ht hH h
  unfold Thin at h
  push Not at h
  obtain ⟨p,hp,large,gt⟩ := h
  have dvd : p^2 ∣ t := (hp.pow_dvd_iff_le_factorization ht.ne').mpr gt
  exact ⟨p,mem_Ioc.mpr ⟨large,(Nat.le_of_dvd ht ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    dvd)).trans hH⟩,dvd⟩

end
end Erdos1189.Dense.Kl
