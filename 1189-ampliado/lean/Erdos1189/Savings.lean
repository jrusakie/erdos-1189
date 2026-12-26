import Erdos1189.Accounts

/-! A uniform saving over the factorial scale at all linear heights.
The statements concern record counts, not virtual-machine time. -/
namespace Erdos1189.Grid
open Finset Filter

theorem cuts_linear {k : ℕ} (big : 2 < width k) (hk : 3 ≤ k) :
    (cuts (width k)).card ≤ 8*k := by
  let b := width k
  have g : b^4 ≤ k+2 := Nat.lt_two_pow_self.le.trans (width_power big)
  have e : b^2 ≤ b^4 := Nat.pow_le_pow_right (by unfold b; omega) (by decide)
  have pos : 1 ≤ b := (by decide : 1 ≤ 2).trans big.le
  calc
    _ ≤ (b+1)^2 := cuts_card _
    _ ≤ (2*b)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*b^2 := by rw [mul_pow,show (2:ℕ)^2 = 4 from rfl]
    _ ≤ _ := by omega

theorem primes_cost {j k : ℕ} (jk : j ≤ 8*k) (hk : 1 ≤ k) :
    2^j + 4*j ≤ 1280^k := by
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) jk
  have ge : j ≤ 2^j := Nat.lt_two_pow_self.le
  calc
    _ ≤ 5*2^(8*k) := by omega
    _ ≤ 5^k*(2^8)^k := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 5)
    _ = _ := by rw [← mul_pow,show (5:ℕ)*2^8 = 1280 by decide]

theorem pow_factorial {c : ℕ} (hc : Real.exp 1 ≤ (c : ℝ)) (k : ℕ) :
    k^k ≤ c^k * k.factorial := by
  have he := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k)
  have hex : Real.exp k ≤ (c:ℝ)^k := by
    simpa only [← Real.exp_nat_mul,mul_one] using
      (pow_le_pow_left₀ (Real.exp_pos 1).le hc k)
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_right hex (by positivity))

theorem box_finite_saving {k x y C c : ℕ} (W : Mask) {U : Mask} (s : U ⊆ Icc 1 x)
    (hk : 3 ≤ k) (kx : k ≤ x) (xc : x ≤ C*k) (hc : Real.exp 1 ≤ (c:ℝ))
    (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (hr : y * y^(16*C+1) ≤ width k) :
    work W U k * y^(k/16) ≤ (1280 * 16^C * C * c)^k * k.factorial := by
  have b : U.card ≤ C*k := (card_le_card s).trans (by rw [Nat.card_Icc]; omega)
  have big : 2 < width k := (show 2 < y*y^(16*C+1) from (by decide : 2 < 2*2).trans_le
    (Nat.mul_le_mul hy (hy.trans (Nat.le_self_pow (by omega) _)))).trans_le hr
  have cx : 16*x ≤ (16*C+1)*k := by
    rw [add_mul,mul_assoc]
    exact (Nat.mul_le_mul_left 16 xc).trans (Nat.le_add_right ..)
  apply (accounts _ s hk kx hy hl (Nat.succ_pos _) cx hr).trans
  have h1 := primes_cost (cuts_linear big hk) (by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 16) b
  have h3 := Nat.pow_le_pow_left xc k
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)).trans ?_
  rw [pow_mul,mul_pow C k]
  calc
    _ ≤ 1280^k * ((16^C)^k * (C^k * (c^k * k.factorial))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_factorial hc k)))
    _ = _ := by simp only [mul_pow,mul_assoc]

theorem layer_finite_saving {k x y C c : ℕ}
    (hk : 3 ≤ k) (kx : k ≤ x) (xc : x ≤ C*k) (hc : Real.exp 1 ≤ (c:ℝ))
    (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (hr : y * y^(16*C+1) ≤ width k) :
    layerSize k x * y^(k/16) ≤ (1280 * 16^C * C * c)^k * k.factorial := by
  have s : pool x ⊆ Icc 1 x :=
    fun d hd => mem_Icc.mpr ⟨le_of_lt (mem_Icc.mp (mem_filter.mp hd).1).1,
      (mem_Icc.mp (mem_filter.mp hd).1).2⟩
  exact box_finite_saving _ s hk kx xc hc hy hl hr

private theorem amplify {a b k z d : ℕ} (p : 0 < z) (le : (a+1)*d ≤ z) (hk : 32 ≤ k)
    (bound : b * (z^32)^(k/16) ≤ a^k * k.factorial) : b*d^k ≤ k.factorial := by
  have cmp : ((a+1)*d)^k ≤ (z^32)^(k/16) := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right p (by omega))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.succ_pos a) k)
  rw [mul_left_comm,← mul_pow]
  exact ((Nat.mul_le_mul_left _ cmp).trans bound).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem arbitrary_saving (C D : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℕ, k ≤ x → x ≤ C*k → ∀ U W : Mask, U ⊆ Icc 1 x →
      work W U k * D^k ≤ k.factorial := by
  obtain ⟨c,hc⟩ := exists_nat_gt (Real.exp 1)
  let r := 1280 * 16^C * C * c + 1
  let z := r*D+c+2
  let y := z^32
  have zy : z ≤ y := Nat.le_self_pow (by decide) _
  have by2 : 2 ≤ z := by unfold z; omega
  have cy : c ≤ y := (show c ≤ z by unfold z; omega).trans zy
  have lg : 1 ≤ Real.log (y : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < y by omega))).mpr
      (hc.le.trans (by exact_mod_cast cy))
  let b := y*y^(16*C+1)
  filter_upwards [eventually_ge_atTop (2^(b^4)),eventually_ge_atTop 32] with k hb hk
  intro x kx xc U W s
  have main := box_finite_saving W s (by omega : 3 ≤ k) kx xc hc.le
    (by2.trans zy) lg (width_large (hb.trans (Nat.le_add_right ..)))
  exact amplify (Nat.succ_pos (r*D+c+1)) ((Nat.le_add_right (r*D) c).trans
    (Nat.le_add_right _ 2)) hk main

theorem uniform_saving (C D : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℕ, k ≤ x → x ≤ C*k → layerSize k x * D^k ≤ k.factorial := by
  filter_upwards [arbitrary_saving C D] with k h
  exact fun x kx xc => h x kx xc (pool x) _ fun d hd =>
    mem_Icc.mpr ⟨le_of_lt (mem_Icc.mp (mem_filter.mp hd).1).1,
      (mem_Icc.mp (mem_filter.mp hd).1).2⟩

end Erdos1189.Grid
