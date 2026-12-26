import Erdos1189.DlClock
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite batch of primes above any prescribed cutoff misses
arbitrarily few integers in every sufficiently long initial interval. -/
namespace Erdos1189.Dense.Dl
open Finset Filter
open scoped Classical
noncomputable section

def misses (P : ℕ → Prop) (H : ℕ) : Scope := (Icc 1 H).filter fun t => ¬ P t
def Sparse (P : ℕ → Prop) (ε : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ((misses P H).card : ℝ) ≤ ε * H

variable {P A B : ℕ → Prop} {ε : ℝ} {S : Scope}

theorem mem_misses {H t : ℕ} : t ∈ misses P H ↔ (0 < t ∧ t ≤ H) ∧ ¬ P t := by
  rw [misses,mem_filter,mem_Icc]
  rfl

theorem Sparse.join (a : Sparse A (ε/2)) (b : Sparse B (ε/2))
    (fp : ∀ t : ℕ, 0 < t → A t → B t → P t) : Sparse P ε := by
  filter_upwards [a,b] with H ha hb
  have sub : misses P H ⊆ misses A H ∪ misses B H := by
    intro t ht
    obtain ⟨le,miss⟩ := mem_misses.mp ht
    by_cases h : A t
    · exact mem_union_right _ (mem_misses.mpr ⟨le,fun k => miss (fp t le.1 h k)⟩)
    exact mem_union_left _ (mem_misses.mpr ⟨le,h⟩)
  have hc : ((misses P H).card : ℝ) ≤ (misses A H).card + ((misses B H).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  linarith

def Clear (K : ℕ) (S : Scope) := ∀ p ∈ S, Nat.Prime p ∧ K < p

theorem half_batch (K : ℕ) : ∃ S, Clear K S ∧ 1/2 ≤ ∑ p ∈ S, (1/(p:ℝ)) := by
  refine ⟨_,?_,one_half_le_sum_primes_ge_one_div (K+1)⟩
  intro p hp
  obtain ⟨inS,out⟩ := mem_sdiff.mp hp
  have pr := Nat.prime_of_mem_primesBelow inS
  exact ⟨pr,by
    by_contra! h
    exact out (Nat.mem_primesBelow.mpr ⟨by omega,pr⟩)⟩

theorem batch (K m : ℕ) : ∃ S, Clear K S ∧ (m:ℝ)/2 ≤ ∑ p ∈ S, (1/(p:ℝ)) := by
  induction m with
  | zero => exact ⟨∅,by simp [Clear],by simp⟩
  | succ m ih =>
    obtain ⟨S,hs,sz⟩ := ih
    obtain ⟨T,ht,tz⟩ := half_batch (max K (S.sup id))
    have dis : Disjoint S T := by
      refine disjoint_left.mpr fun p hp hq => ?_
      have le : p ≤ S.sup id := le_sup (f:=id) hp
      exact (ht p hq).2.not_ge (le.trans (le_max_right ..))
    refine ⟨S ∪ T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with x|x
      · exact hs p x
      exact ⟨(ht p x).1,(le_max_left ..).trans_lt (ht p x).2⟩
    rw [sum_union dis,Nat.cast_succ]
    linarith

theorem mass_prod (hs : ∀ p ∈ S, Nat.Prime p) :
    (1 + ∑ p ∈ S, (1/(p:ℝ))) * ∏ p ∈ S, (1 - 1/(p:ℝ)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have sub : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hpos : 0 ≤ ∏ q ∈ S, (1 - 1/(q:ℝ)) := by
      apply Finset.prod_nonneg
      intro q hq
      have l : (1:ℝ) ≤ q := by exact_mod_cast (sub q hq).one_lt.le
      exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one l |>.trans_eq (one_div_one))
    rw [sum_insert out,prod_insert out,← mul_assoc]
    apply le_trans _ (ih sub)
    apply mul_le_mul_of_nonneg_right _ hpos
    have sn : 0 ≤ ∑ q ∈ S, (1/(q:ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
    have ps : 0 ≤ 1/(p:ℝ) := by positivity
    nlinarith [mul_nonneg sn ps]

theorem tiny_phi (K : ℕ) (he : 0 < ε) : ∃ S, Clear K S ∧ 3 ≤ S.card ∧
    ((volume S).totient : ℝ) ≤ ε * (volume S : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (6:ℝ) (2/ε))
  obtain ⟨S,hs,sz⟩ := batch K m
  have pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (hs p hp).1
  refine ⟨S,hs,?_,?_⟩
  · have le : (∑ p ∈ S, (1/(p:ℝ))) ≤ S.card := by
      have cmp := Finset.sum_le_sum (s:=S) (f:=fun p : ℕ => (1/(p:ℝ))) (g:=fun _ => (1:ℝ))
        fun p hp => (one_div_le_one_div_of_le (zero_lt_one : (0:ℝ) < 1)
          (by exact_mod_cast (pr p hp).one_lt.le : (1:ℝ) ≤ p)).trans_eq one_div_one
      simpa using cmp
    have : (3:ℝ) ≤ S.card := by linarith [max_lt_iff.mp hm |>.1]
    exact_mod_cast this
  have tot := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (volume S))
  rw [show (volume S).primeFactors = S from Nat.primeFactors_prod pr] at tot
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at tot
  rw [tot,mul_comm ε]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [← one_div]
  have pos : 0 < 1 + ∑ p ∈ S, (1/(p:ℝ)) := by positivity
  apply le_of_mul_le_mul_left _ pos
  refine (mass_prod pr).trans ?_
  have h := (div_lt_iff₀ he).mp (max_lt_iff.mp hm).2
  nlinarith [mul_le_mul_of_nonneg_right sz he.le]

end
end Erdos1189.Dense.Dl
