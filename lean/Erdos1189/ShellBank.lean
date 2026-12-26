import Erdos1189.ShellNear

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}


/-! Amortize over all the distinct pool sizes before the first
success, including the first few sizes on which n-q < k. -/

variable {q b : ℕ}

def bank (k q b n : ℕ) := 2^b * (n+1-k + 4*(n-q).choose k)

theorem bank_mono (e : n ≤ m) : bank k q b n ≤ bank k q b m :=
  Nat.mul_le_mul_left _ (Nat.add_le_add (by omega)
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))))

theorem size_drop (p : 0 < k) (t : 2*n ≤ 3*k) (q : ℕ) :
    2*(n-1-q).choose k ≤ (n-q).choose k := by
  by_cases v : n ≤ q
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-1-q < k)]
    simp
  let d := n-1-q
  have g : n-q = d+1 := by unfold d; omega
  rw [g]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rw [mul_assoc,Nat.choose_mul_succ_eq,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by unfold d; omega)

theorem bank_step (p : 0 < k) (v : k ≤ n) (t : 2*n ≤ 3*k) (l : m < n) :
    bank k q b m + (2^b + 2^b * (2*(n-q).choose k)) ≤ bank k q b n := by
  have e := size_drop p t q
  have g := Nat.choose_le_choose k (show m-q ≤ n-1-q by omega)
  rw [bank,bank]
  conv_lhs => rhs; lhs; rw [←mul_one (2^b)]
  rw [←mul_add,←mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem bank_le (p : 0 < k) (e : k+q ≤ n) :
    bank k q b n ≤ (2^b * (q+5)) * (n-q).choose k := by
  have t : k ≤ n-q := by omega
  have u : n-q-k+1 ≤ (n-q).choose k := by
    rw [←Nat.choose_symm t]
    exact (Nat.choose_succ_self_right _).symm.le.trans (Nat.choose_le_choose _ (by omega))
  rw [bank,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul]
  have z : q ≤ q * (n-q).choose k := Nat.le_mul_of_pos_right _ (Nat.choose_pos t)
  omega

theorem small_in_pool (f : 12 + b*(b+1) ≤ x) : Icc 2 b ⊆ Hull.stockAt x := by
  rw [Hull.stock_eq]
  intro i l
  obtain ⟨r,y⟩ := mem_Icc.mp l
  have t : b ≤ b*(b+1) := Nat.le_mul_of_pos_right b (Nat.succ_pos b)
  have t₁ : b*(b+1) ≤ x := by omega
  exact Hull.mem_labels.mpr ⟨r,by omega,by omega,Hull.fits_small
    ((Nat.mul_le_mul y (Nat.succ_le_succ y)).trans t₁) (by omega)⟩

theorem pool_mono (t : x ≤ m) : Hull.stockAt x ⊆ Hull.stockAt m := by
  intro i l
  obtain ⟨r,y⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨Icc_subset_Icc_right t r,y.trans t⟩

theorem pools_grow (p : Short q b) (l : b < k) (f : (12+b*(b+1)) ≤ k)
    (y : m ∈ largestModulus k) : k+q ≤ (Hull.stockAt m).card := by
  have t := size_lower y
  obtain ⟨G,g,c,a⟩ := y
  have v := Hull.covers g (fun _ i => a.2 i)
  have w := (omitted p g (l.trans_eq c.symm)).trans
    (card_le_card (sdiff_subset_sdiff (small_in_pool (f.trans (by omega : k ≤ m))) Subset.rfl))
  have u := card_le_card v
  rw [card_sdiff_of_subset v] at w
  omega

end
end Erdos1189.Shell
