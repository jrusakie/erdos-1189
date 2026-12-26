import Erdos1189.FiRatio
import Erdos1189.FiCut

/-! Supports of size at most a quarter of the stock. Prefixes and small
lists use an initial segment enlarged by the slack. A single block can be
counted by first designating an arbitrary one of its labels. -/
namespace Erdos1189.Fixed
open Filter

def lowCost (k j : ℕ) :=
  (j+(Shell.stock k-k)+64*Grid.threshold k+1+cutoff k).choose j +
    Shell.stock k * (64*Grid.threshold k).choose (j-1)

private theorem Fi.combine {k q N M j L l : ℕ}
    (big : k+q ≤ N) (shift : 4*q ≤ k) (start : 2 ≤ j) (stop : 4*j ≤ N)
    (small : 4*(2*M+1)*(N-k+L+2+l) < k) :
    M*((j+(N-k)+L+1+l).choose j + N*L.choose (j-1)) < (N-q).choose j := by
  let K := 2*M+1
  let A := N-k+L+2+l
  let x := j+(N-k)+L+1+l
  have hk : 0 < K := by unfold K; omega
  have hA : 4*(K*A) < k := (mul_assoc 4 K A) ▸ small
  have hle : A ≤ K*A := Nat.le_mul_of_pos_left _ hk
  have rem : N ≤ 2*(N-q-(j-1)) := by omega
  have eq : x = (j-1)+A := by unfold x A; omega
  have sub : x ≤ N-q := by omega
  have gap : K*(x-(j-1)) ≤ N-q-(j-1) := by
    rw [show x-(j-1) = A by omega]
    omega
  have block : 4*K*L ≤ N-q :=
    (Nat.mul_le_mul_left (4*K) (show L ≤ A by unfold A; omega)).trans (small.le.trans (by omega))
  have prefixBill := prefix_pay (by omega : 0 < j) sub gap
  have blockBill := block_pay start hk rem block
  let total := x.choose j + N*L.choose (j-1)
  have both : (2*M+1)*total ≤ (N-q).choose j + (N-q).choose j := by
    rw [show 2*M+1 = K from rfl,show total = x.choose j + N*L.choose (j-1) from rfl,mul_add]
    exact Nat.add_le_add prefixBill blockBill
  change M*total < (N-q).choose j
  have pos : 0 < (N-q).choose j := Nat.choose_pos (by omega)
  rw [add_mul,one_mul,mul_assoc] at both
  by_cases z : total = 0
  · simpa [z] using pos
  omega

theorem low_small (sm : ∀ L : ℕ, ∀ᶠ k : ℕ in atTop, L*Grid.threshold k < k)
    (q M : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2 ≤ j → 4*j ≤ Shell.stock k →
      M * lowCost k j < (Shell.stock k-q).choose j := by
  obtain ⟨_,hg⟩ := Shell.bound_shift q
  filter_upwards [hg, eventually_ge_atTop (4*q),Fi.slack_small sm (4*(2*M+1))]
    with k h s b
  intro j hj sj
  exact Fi.combine h.1 s hj sj b

end Erdos1189.Fixed
