import Erdos1189.FgPower

namespace Erdos1189.Fixed
open Filter

/-! The shift in the first coefficient is useful uniformly near k.
The condition involving the threshold is what makes the deficit
small compared with the current rank i. -/
theorem Fg.near {n k i q t L : ℕ} (a : (4*L)*(n-k) < k) (b : (4*L)*t < k)
    (e : k ≤ 2*i) (s : 3*k ≤ 3*i+t) : L*(n-q-i) < i := by
  have cmp := Nat.mul_le_mul_left L (show n-q-i ≤ (n-k)+t by omega)
  rw [mul_add] at cmp
  rw [mul_assoc] at a b
  omega

theorem high_small (sm : ∀ L : ℕ, ∀ᶠ k : ℕ in atTop, L * Grid.threshold k < k)
    (q b M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ i : ℕ, i ≤ k → Shell.stock k ≤ 2*i →
      3*k ≤ 3*i+Grid.threshold k →
      M * (2^b * (2*(Shell.stock k-(q+1)).choose i) +
        (Shell.stock k+2)^6 * (2^cutoff k + 2*(Shell.stock k).choose (Fc.above k))) <
      (Shell.stock k-q).choose i := by
  let C := 2^b*2 + 4^6*(Nat.factorial 7 + 2)
  obtain ⟨d,_,short⟩ := Shell.short_exists (q+1+7)
  filter_upwards [eventually_ge_atTop 5,eventually_gt_atTop d,eventually_ge_atTop (12+d*(d+1)),
    Shell.small_deficit 2,Shell.small_deficit (4*(M*C)),sm (4*(M*C)),
    eventually_ge_atTop (2^(q+1+2))] with k a c f d2 dC tC lk
  intro i e h s
  have gap : k+(q+1)+7 ≤ Shell.stock k := by
    rw [Nat.add_assoc]
    exact Shell.pools_grow short c f (Dense.answer_least a).1
  have p : 0 < k := by omega
  have hq : q+1+2 ≤ cutoff k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) p.ne').mpr lk
  have ex := (Fg.exceptional p gap (by omega) hq).trans
    (Nat.mul_le_mul_left _ (Fg.rank_mono e (by omega)))
  refine Shell.shift_step (C:=C) ?_ (by omega) (Fg.near dC tC (by omega) s)
  unfold C
  rw [add_mul,mul_assoc (2^b),Nat.sub_sub]
  exact Nat.add_le_add_left ex _

end Erdos1189.Fixed
