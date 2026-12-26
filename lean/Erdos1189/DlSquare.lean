import Erdos1189.DlSieve
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log

/-! A bound for the excluded multipliers independent of the marker set.
Below a fixed cutoff we control the first overlarge power directly.
Above it we remove all multiples of squares. -/
namespace Erdos1189.Dense.Dl
open Finset Filter
open scoped Classical
noncomputable section

def Short (K n t : ℕ) := ∀ p : ℕ, Nat.Prime p → p ≤ K → p^(t.factorization p) ≤ n
def Thin (K t : ℕ) := ∀ p : ℕ, Nat.Prime p → K < p → t.factorization p ≤ 1

variable {K n H : ℕ} {ε : ℝ}

theorem union_bound {P : ℕ → Prop} {S : Scope} {f : ℕ → ℕ}
    (bad : ∀ t, 0 < t → t ≤ H → ¬P t → ∃ p ∈ S, f p ∣ t) :
    ((misses P H).card : ℝ) ≤ (∑ p ∈ S, 1/(f p : ℝ)) * H := by
  let R (p : ℕ) := (range H.succ).filter fun t => t ≠ 0 ∧ f p ∣ t
  have sub : misses P H ⊆ S.biUnion R := by
    intro t ht
    obtain ⟨⟨a,b⟩,h⟩ := mem_misses.mp ht
    obtain ⟨p,hp,d⟩ := bad t a b h
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr (by omega),a.ne',d⟩⟩
  have hc : (misses P H).card ≤ ∑ p ∈ S, H / f p := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun p _ => (Nat.card_multiples' H (f p)).le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_sum,sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_comm,mul_one_div]
  exact Nat.cast_div_le

theorem short_bound (K : ℕ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ H : ℕ,
    ((misses (Short K n) H).card : ℝ) ≤ ε * H := by
  obtain ⟨r,hr⟩ := exists_nat_gt (((Nat.primesLE K).card : ℝ) / ε)
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop 1] with n hn pos
  intro H
  let f (p : ℕ) := p^(Nat.log p n + 1)
  have bd : (∑ p ∈ Nat.primesLE K, 1/(f p : ℝ)) ≤ ε := by
    calc
      _ ≤ ∑ _p ∈ Nat.primesLE K, 1/(n:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have h : n < f p := Nat.lt_pow_succ_log_self (Nat.mem_primesLE.mp hp).2.one_lt _
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.le)
      _ ≤ ε := by
        rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity),mul_comm]
        exact ((div_lt_iff₀ he).mp hr).le.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he.le)
  refine (union_bound (S:=Nat.primesLE K) (f:=f) ?_).trans
    (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg _))
  intro t ht _ h
  unfold Short at h
  push Not at h
  obtain ⟨p,hp,le,gt⟩ := h
  exact ⟨p,Nat.mem_primesLE.mpr ⟨le,hp⟩,
    (hp.pow_dvd_iff_le_factorization ht.ne').mpr (Nat.log_lt_of_lt_pow (Nat.ne_of_gt pos) gt)⟩

theorem square_bound (he : 0 < ε) : ∃ K : ℕ, 2 ≤ K ∧ ∀ H : ℕ,
    ((misses (Thin K) H).card : ℝ) ≤ ε * H := by
  obtain ⟨A,hA⟩ := summable_iff_vanishing_norm.mp
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) ε he
  let K := max 2 (A.sup id)
  refine ⟨K,le_max_left ..,?_⟩
  intro H
  have dis : Disjoint (Ioc K H) A := by
    refine disjoint_left.mpr fun p hp ha => ?_
    have le : p ≤ A.sup id := le_sup (f:=id) ha
    exact (mem_Ioc.mp hp).1.not_ge (le.trans (le_max_right ..))
  have bd : (∑ p ∈ Ioc K H, 1/(↑(p^2 : ℕ) : ℝ)) ≤ ε := by
    have le := hA _ dis
    simp only [Real.norm_eq_abs] at le
    simp only [Nat.cast_pow]
    exact (le_abs_self _).trans le.le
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
end Erdos1189.Dense.Dl
