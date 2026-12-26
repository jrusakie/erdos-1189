import Erdos1189.FhScale
import Erdos1189.FcFund

/-! Move the lower index down by a fraction of the block threshold.
All intermediate ranks lie between that index and its reflection. -/
namespace Erdos1189.Fixed
open Filter Grid
noncomputable section

def midCost (k : ℕ) :=
  (Shell.stock k).choose k * (Shell.stock k+2)^8 * 2^(64*Grid.threshold k)

private theorem rise {n r s : ℕ} (a : r ≤ s) (b : s ≤ n/2) :
    n.choose r ≤ n.choose s := by
  induction s, a using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left b)

theorem choose_between {n m j : ℕ} (h : m ≤ n) (l : n-m ≤ j) (u : j ≤ m) :
    n.choose m ≤ n.choose j := by
  rw [← Nat.choose_symm h]
  by_cases b : j ≤ n/2
  · exact rise l b
  rw [← Nat.choose_symm (u.trans h)]
  exact rise (Nat.sub_le_sub_left u n) (by omega)

private theorem gain_step {n m A : ℕ} (h : A*(n-m) ≤ m+1) :
    A*n.choose (m+1) ≤ n.choose m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
  rw [mul_assoc, Nat.choose_succ_right_eq, mul_left_comm]
  exact Nat.mul_le_mul_left _ h

theorem gain_many {n m A : ℕ} (h : A*(n-m) ≤ m+1) (s : ℕ) :
    A^s * n.choose (m+s) ≤ n.choose m := by
  induction s with
  | zero => simp
  | succ s ih =>
    have step : A*(n-(m+s)) ≤ m+s+1 :=
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.le_add_right ..) n)).trans
        (h.trans (by omega))
    rw [show m+(s+1) = m+s+1 from rfl, pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ (gain_step step)).trans ih

theorem cutoff_large (L : ℕ) : ∀ᶠ k : ℕ in atTop, L ≤ cutoff k := by
  filter_upwards [eventually_ge_atTop (2^L)] with k h
  exact Nat.le_log_of_pow_le (by decide) h

/-- The diagonal shift costs at most 2^q. The gain per downward step
can be any prescribed natural number, uniformly over the stated ranks. -/
theorem shifted_gain (q A : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ,
    Shell.stock k ≤ 4*j → 3*j+Grid.threshold k ≤ 3*k →
    A^(Grid.threshold k/4-q) * (Shell.stock k).choose k ≤
      2^q * (Shell.stock k-q).choose j := by
  obtain ⟨_,gap⟩ := Shell.bound_shift q
  filter_upwards [gap, Shell.small_deficit (8*A+8),threshold_small (8*A+8),
    cutoff_small 1,cutoff_large (4*q+4)] with k v dh dt t l
  intro j hj gj
  let n := Shell.stock k
  let T := Grid.threshold k
  let m := k-T/4
  have hn : k+q ≤ n := v.1
  change (8*A+8)*(n-k) < k at dh
  change (8*A+8)*T < k at dt
  rw [add_mul, mul_assoc] at dh dt
  change 1*cutoff k < T at t
  have hm : A*((n-q)-m) ≤ m+1 := by
    refine (Nat.mul_le_mul_left A (show (n-q)-m ≤ n-k+T by unfold m; omega)).trans ?_
    rw [mul_add]
    unfold m
    omega
  have g : A^(T/4-q) * (n-q).choose (k-q) ≤ (n-q).choose m := by
    have r := gain_many hm (T/4-q)
    rw [show m+(T/4-q) = k-q by unfold m; omega] at r
    exact r
  change n ≤ 4*j at hj
  change 3*j+T ≤ 3*k at gj
  have u : (n-q).choose m ≤ (n-q).choose j :=
    choose_between (by unfold m; omega) (by unfold m; omega) (by unfold m; omega)
  have tilt : n.choose k ≤ 2^q * (n-q).choose (k-q) := by
    have r := Fc.tilt q (show k-q+q ≤ n by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : q ≤ k)] at r
    exact r
  refine (Nat.mul_le_mul_left _ tilt).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (g.trans u)

end
end Erdos1189.Fixed
