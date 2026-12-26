import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Erdos1189.Supply
open Finset

def band (n a : ℕ) := Nat.primesLE (n^(a+1)) \ Nat.primesLE (n^a)

theorem mem_band {n a p : ℕ} : p ∈ band n a ↔ p.Prime ∧ n^a < p ∧ p ≤ n^(a+1) := by
  rw [band, Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  grind

structure Rich (n : ℕ) : Prop where
  large : 9600 ≤ n
  mass : ∀ a N : ℕ, 1 ≤ a → a+1 ≤ 75 → n^(a+1) ≤ N →
    N ≤ 4800 * ∑ p ∈ band n a, N / p

theorem floor_twice (N p : ℕ) (hp : 0 < p) (le : p ≤ N) : N ≤ 2*p*(N/p) := by
  have pos := Nat.div_pos le hp
  have he := Nat.div_add_mod N p
  have lt := Nat.mod_lt N hp
  have := Nat.le_mul_of_pos_right p pos
  rw [mul_assoc]
  omega

theorem small_block (a N s : ℕ)
    (plenty : 32^a ≤ (a+1) * (band 32 a).card)
    (scale : a+1 ≤ 75*s) (hN : 32^(a+1) ≤ N) :
    N ≤ 4800 * s * ∑ p ∈ band 32 a, N/p := by
  have step (p) (hp : p ∈ band 32 a) : N ≤ (2*32^(a+1)) * (N/p) := by
    obtain ⟨prime,_,le⟩ := mem_band.mp hp
    exact (floor_twice N p prime.pos (le.trans hN)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le))
  apply le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 32) a)
  calc
    _ ≤ (75*s) * ((band 32 a).card * N) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (plenty.trans (Nat.mul_le_mul_right _ scale))
    _ ≤ (75*s) * ((2*32^(a+1)) * ∑ p ∈ band 32 a, N/p) := by
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      simpa only [sum_const, nsmul_eq_mul,Nat.cast_id] using sum_le_sum step
    _ = _ := by rw [pow_succ]; ring

theorem enough (s : ℕ) (sz : 9600 ≤ s)
    (blocks : ∀ a ≥ s, 32^a ≤ (a+1) * (band 32 a).card) : Rich (32^s) := by
  refine ⟨sz.trans ((show s < 32^s from Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 32) s)).le),?_⟩
  intro a N lo hi hN
  let B i := band 32 (s*a+i)
  have he (i) (hi' : i ∈ range s) : s*a+i+1 ≤ s*(a+1) := by
    rw [mul_add,mul_one]
    have := mem_range.mp hi'
    omega
  have inc : (range s).biUnion B ⊆ band (32^s) a := by
    intro p hp
    obtain ⟨i,hi',h⟩ := mem_biUnion.mp hp
    obtain ⟨pr,l,r⟩ := mem_band.mp h
    rw [mem_band,← pow_mul,← pow_mul]
    exact ⟨pr,(Nat.pow_le_pow_right (by decide) (Nat.le_add_right (s*a) i)).trans_lt l,
      r.trans (Nat.pow_le_pow_right (by decide) (he i hi'))⟩
  have sep : Set.PairwiseDisjoint (range s : Set ℕ) B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨_,u,v⟩ := mem_band.mp h₁
    obtain ⟨_,x,y⟩ := mem_band.mp h₂
    rcases Ne.lt_or_gt ne with l|l
    · exact x.not_ge (v.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact u.not_ge (y.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have step (i) (hi' : i ∈ range s) : N ≤ 4800*s * ∑ p ∈ B i, N/p := by
    apply small_block _ _ _ (blocks _ ((Nat.le_mul_of_pos_right _ lo).trans (Nat.le_add_right _ _)))
    · rw [mul_comm 75]
      exact (he i hi').trans (Nat.mul_le_mul_left _ hi)
    · rw [← pow_mul] at hN
      exact (Nat.pow_le_pow_right (by decide) (he i hi')).trans hN
  have cut := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_range,← mul_sum,← sum_biUnion sep,
    mul_comm 4800,mul_assoc] at cut
  apply le_of_mul_le_mul_left _ (show 0 < s by omega)
  exact cut.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => Nat.zero_le _)))

theorem Rich.positive {n} (hn : Rich n) : 0 < n := (by decide : 0 < 9600).trans_le hn.large

theorem Rich.many {n a : ℕ} (hn : Rich n) (lo : 1 ≤ a) (hi : a+1 ≤ 75) :
    n^a ≤ 4800 * (band n a).card := by
  have step (p) (hp : p ∈ band n a) : n^(a+1)/p ≤ n := by
    obtain ⟨prime,le,_⟩ := mem_band.mp hp
    calc
      _ ≤ n^a*n/n^a := by rw [pow_succ]; exact Nat.div_le_div_left le.le (pow_pos hn.positive _)
      _ = _ := Nat.mul_div_cancel_left _ (pow_pos hn.positive _)
  have ans := (hn.mass a _ lo hi le_rfl).trans (Nat.mul_le_mul_left _ (sum_le_sum step))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_assoc,pow_succ] at ans
  exact le_of_mul_le_mul_right ans hn.positive

end Erdos1189.Supply
