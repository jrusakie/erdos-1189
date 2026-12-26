import Erdos1189.KlTags

/-! A short window below both batches provides the distinguished
primes, with a large gap above their total sum. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

theorem reserve_size : ∀ᶠ D : ℕ in atTop, ∀ s : ℕ, s ≤ 2^(600*D) →
    8 * D^3 * (s + (600*D)^2 + 2) ≤ 32^(D^2) := by
  filter_upwards [poly_exp 8 3, poly_exp 360002 2, eventually_ge_atTop 607] with D a b dp
  intro s hs
  have pos : 0 < D := by omega
  have z : 1 ≤ D^2 := Nat.one_le_pow _ _ pos
  have e : (600*D)^2 + 2 ≤ 2^(600*D) :=
    (show (600*D)^2 + 2 ≤ 360002 * D^2 by nlinarith only [z]).trans
      (b.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have lim : D+(600*D+1) ≤ 5*D^2 := by
    have := (Nat.mul_le_mul_right D dp).trans_eq (pow_two _).symm
    omega
  calc
    _ ≤ 2^D * (2^(600*D) + 2^(600*D)) := Nat.mul_le_mul a (by omega)
    _ = 2^(D+(600*D+1)) := by rw [pow_add,pow_succ]; ring
    _ ≤ _ := by rw [power32]; exact Nat.pow_le_pow_right (by decide) lim

theorem reserve_sum (dp : 607 ≤ D) (hs : s ≤ 2^(600*D)) :
    s + s * 32^(D^2+1) ≤ 2^(D^3) := by
  have pos : 0 < D := by omega
  have hi : 600*D + 5*(D^2+1) + 1 ≤ D^3 := by
    have z := Nat.le_self_pow (by decide : 2 ≠ 0) D
    exact (show 600*D + 5*(D^2+1) + 1 ≤ 607*D^2 by omega).trans
      (poly_step (by decide) dp pos)
  have low : s ≤ s * 32^(D^2+1) := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ 2^(600*D) * 32^(D^2+1) + 2^(600*D) * 32^(D^2+1) :=
      Nat.add_le_add (low.trans (Nat.mul_le_mul_right _ hs)) (Nat.mul_le_mul_right _ hs)
    _ = 2^(600*D + 5*(D^2+1) + 1) := by rw [power32,pow_succ,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hi

theorem distinguished : ∀ᶠ D : ℕ in atTop, ∀ s : ℕ, s ≤ 2^(600*D) →
    ∃ R : Scope, R.card = s ∧ Zone D R ∧
      (∀ p ∈ R, 8 * D^3 * (s + (600*D)^2 + 2) < p) ∧ s + ∑ p ∈ R, p ≤ 2^(D^3) := by
  obtain ⟨s₀,full⟩ := Supply.blocks
  filter_upwards [reserve_size,eventually_ge_atTop 607,eventually_ge_atTop s₀] with D sz dp late
  intro s hs
  have pos : 0 < D := by omega
  have small := sz s hs
  have z : 1 ≤ D^2 := Nat.one_le_pow _ _ pos
  have c : D^2+1 ≤ 8*D^3 := by
    have := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
    omega
  have card : s ≤ (Supply.band 32 (D^2)).card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (D^2))
    exact (Nat.mul_le_mul c (by omega)).trans (small.trans
      (full _ (late.trans (Nat.le_self_pow (by decide) _))))
  obtain ⟨R,sub,eq⟩ := exists_subset_card_eq card
  refine ⟨R,eq,?_,fun p hp => small.trans_lt (Supply.mem_band.mp (sub hp)).2.1,?_⟩
  · intro p hp
    obtain ⟨pr,lo,hi⟩ := Supply.mem_band.mp (sub hp)
    refine ⟨pr,(Nat.pow_le_pow_left (by decide : 2 ≤ 32) _).trans_lt lo,hi.trans ?_⟩
    rw [power32]
    exact Nat.pow_le_pow_right (by decide) ((show 5*(D^2+1) ≤ 10*D^2 by omega).trans
      (poly_step (by decide) (by omega) pos))
  refine le_trans (Nat.add_le_add_left ?_ s) (reserve_sum dp hs)
  calc
    _ ≤ ∑ _p ∈ R, 32^(D^2+1) := sum_le_sum fun p hp => (Supply.mem_band.mp (sub hp)).2.2
    _ = _ := by rw [sum_const,eq,smul_eq_mul]

theorem both_spec (dp : 0 < D) : ∀ p ∈ both D,
    Nat.Prime p ∧ 2^(D^3) < p ∧ p ≤ 2^(D^200) := by
  have cmp {i j : ℕ} (h : i ≤ j) : 2^(D^i) ≤ 2^(D^j) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right dp h)
  intro p hp
  rcases mem_union.mp hp with a|b
  · obtain ⟨⟨l,u⟩,pr⟩ := mem_batch.mp a
    exact ⟨pr,l,u.trans (cmp (by decide))⟩
  obtain ⟨⟨l,u⟩,pr⟩ := mem_batch.mp b
  exact ⟨pr,(cmp (by decide)).trans_lt l,u.trans (cmp (by decide))⟩

end
end Erdos1189.Dense.Kl
