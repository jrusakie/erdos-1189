import Erdos1189.FcFund

/-! Uniform bounds for low ranks. Moving the lower index down once
cancels the rank in the prefix cost. For a block, scaling the upper
index pays for the distinguished label and the remaining factor j. -/
namespace Erdos1189.Fixed.Fi

variable {x n b j K N : ℕ}

theorem scale_choose (j : ℕ) (hb : 0 < b) (h : b*x ≤ n) :
    b^j * x.choose j ≤ n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : b*(x-j) ≤ n-j := by
      have u : j ≤ b*j := Nat.le_mul_of_pos_left j hb
      rw [Nat.mul_sub]
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, pow_succ]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul ih step)

theorem prefix_pay (hj : 0 < j) (sub : x ≤ n) (gap : K*(x-(j-1)) ≤ n-(j-1)) :
    K * x.choose j ≤ n.choose j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.succ_sub_one] at gap
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [mul_assoc,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,mul_left_comm]
  exact Nat.mul_le_mul (Nat.choose_le_choose _ sub) gap

theorem block_pay (hj : 2 ≤ j) (hk : 0 < K) (hn : N ≤ 2*(n-(j-1)))
    (hs : 4*K*x ≤ n) :
    K * (N * x.choose (j-1)) ≤ n.choose j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [Nat.succ_sub_one] at hn ⊢
  have hp : (i+1) * (2*K) ≤ (4*K)^i := by
    rw [show 4*K = 2*(2*K) by ring, mul_pow]
    refine Nat.mul_le_mul Nat.lt_two_pow_self ?_
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2*K) (by omega : 1 ≤ i)
  have pay := scale_choose i (by omega : 0 < 4*K) hs
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [Nat.choose_succ_right_eq]
  calc
    _ ≤ K*(2*(n-i) * x.choose i) * (i+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn))
    _ = ((i+1)*(2*K)*x.choose i) * (n-i) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hp).trans pay)

end Erdos1189.Fixed.Fi
