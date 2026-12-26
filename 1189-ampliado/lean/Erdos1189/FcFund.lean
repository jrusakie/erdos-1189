import Erdos1189.FcShift

namespace Erdos1189.Fixed
open Filter

/-! The two exceptional families cost at most a constant times the
shifted coefficient. This comparison needs only three spare places
beyond the fixed shift. -/
theorem Fc.fund_bound {k n q b : ℕ} (p : 0 < k) (h : 2*n ≤ 3*k)
    (gap : k+q+3 ≤ n) (hq : q+1 ≤ cutoff k) :
    fund k q b n ≤ (2^b*12+64)*(n-q).choose k := by
  have pay : (n+1-k) * fee k n ≤ 64*(n-q).choose k := calc
    _ = ((n+1-k)*(n+2))*(2^cutoff k + 2*n.choose (above k)) := by rw [fee,mul_assoc]
    _ ≤ (2*k*(4*k))*(k + 2*n.choose (above k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
        (Nat.add_le_add_right (Nat.pow_log_le_self _ p.ne') _)
    _ = 8*k^3 + 16*(k^2*n.choose (above k)) := by ring
    _ ≤ _ := by
      have c := cubic gap
      have t := tall_small (by omega : k+q ≤ n) h hq
      omega
  rw [fund,add_mul,mul_assoc (2^b)]
  exact Nat.add_le_add_left pay _

theorem fund_small (q b L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L*fund k (q+1) b (Shell.stock k) < (Shell.stock k-q).choose k := by
  let C := 2^b*12+64
  obtain ⟨d,_,s⟩ := Shell.short_exists (q+1+3)
  filter_upwards [eventually_ge_atTop 5,eventually_gt_atTop d,eventually_ge_atTop (12+d*(d+1)),
    Shell.small_deficit 2,Shell.small_deficit (L*C),eventually_ge_atTop (2^(q+2))]
    with k a c f d2 dC lk
  have gap : k+(q+1)+3 ≤ Shell.stock k := by
    rw [Nat.add_assoc]
    exact Shell.pools_grow s c f (Dense.answer_least a).1
  have hp : 0 < k := by omega
  have hq : (q+1)+1 ≤ cutoff k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp.ne').mpr lk
  have h : fund k (q+1) b (Shell.stock k) ≤ C * (Shell.stock k-(q+1)).choose k :=
    Fc.fund_bound hp (by omega) gap hq
  rw [←Nat.sub_sub] at h
  exact Shell.shift_step h (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_left _
    (by omega : Shell.stock k-q-k ≤ Shell.stock k-k)) dC)

end Erdos1189.Fixed
