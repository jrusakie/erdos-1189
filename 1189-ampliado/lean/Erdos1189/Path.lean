import Erdos1189.Savings
import Erdos1189.Linear

/-! All cutoffs of the actual doubling rule together. -/
namespace Erdos1189.Grid
open Finset Filter
noncomputable section

def through (k : ℕ) : ℕ → ℕ → ℕ
  | 0,x => layerSize k x
  | t+1,x => layerSize k x + if (heights k x).Nonempty then 0 else through k t (x*2)

def records (k : ℕ) := through k k (k+1)

private theorem certifies (H : ℕ → Mask) (L : Set ℕ)
    (hh : ∀ {x n}, n ∈ H x ↔ n ∈ L ∧ n ≤ x)
    {n x : ℕ} (hn : n ∈ L) (hx : n ≤ x) : (H x).Nonempty :=
  ⟨n,hh.mpr ⟨hn,hx⟩⟩

theorem through_le {k n C a b : ℕ} (hn : n ∈ largestModulus k)
    (bound : ∀ x, k ≤ x → x ≤ C*k → layerSize k x * a ≤ b)
    (cap : 2*n ≤ C*k) (t x : ℕ) (kx : k ≤ x) (le : x ≤ C*k) :
    through k t x * a ≤ (t+1) * b := by
  induction t generalizing x with
  | zero =>
    rw [through,zero_add,one_mul]
    exact bound x kx le
  | succ t ih =>
    rw [through,add_mul,Nat.succ_mul,add_comm]
    refine Nat.add_le_add ?_ (bound x kx le)
    split
    · simp
    · rename_i h
      have small : x < n := lt_of_not_ge fun e => h (certifies (heights k) (largestModulus k) heights_iff hn e)
      exact ih (x*2) (by omega) (by omega)

theorem total_saving (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, records k * D^k ≤ k.factorial := by
  obtain ⟨C,h⟩ := minimum_linear
  filter_upwards [eventually_ge_atTop 5, uniform_saving (2*C) (2*D)] with k hk hc
  obtain ⟨n,he,lo,hi⟩ := h k hk
  have cap : 2*n ≤ 2*C*k := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hi
  have hs := through_le (minimum_sound he).1 hc cap k (k+1) (by omega) (by omega)
  rw [mul_pow,mul_left_comm] at hs
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : (0:ℕ) < 2) k)
  exact hs.trans (Nat.mul_le_mul_right _ (show k+1 ≤ 2^k from Nat.lt_two_pow_self))

theorem raw_assignments {k : ℕ} {S : Mask} (h : ∀ d ∈ S, 1 < d) (c : S.card = k) :
    (k+1).factorial ≤ ∏ d ∈ S, d := by
  induction k generalizing S with
  | zero => simp [card_eq_zero.mp c]
  | succ k ih =>
    have ne := card_pos.mp (by omega : 0 < S.card)
    let d := S.max' ne
    have hd : d ∈ S := max'_mem _ _
    have sub : S ⊆ Icc 2 d := fun z hz => mem_Icc.mpr ⟨h z hz,le_max' _ _ hz⟩
    have sz := card_le_card sub
    rw [Nat.card_Icc,c] at sz
    have ca : (S.erase d).card = k := by rw [card_erase_of_mem hd,c]; rfl
    rw [Nat.factorial_succ,← mul_prod_erase _ _ hd]
    exact Nat.mul_le_mul (by omega) (ih (fun z hz => h _ (mem_of_mem_erase hz)) ca)

theorem versus_one_support (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ S : Mask, (∀ d ∈ S, 1 < d) → S.card = k →
      records k * D^k < ∏ d ∈ S, d := by
  filter_upwards [total_saving D,eventually_ge_atTop 1] with k hk kp
  intro S hs ck
  apply lt_of_le_of_lt hk
  apply lt_of_lt_of_le _ (raw_assignments hs ck)
  rw [Nat.factorial_succ]
  exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)

end
end Erdos1189.Grid
