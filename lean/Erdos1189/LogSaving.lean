import Erdos1189.TripCost
/-! An integer, uniform logarithmic saving. The exponent is fixed
independently of every exponential overhead that one wishes to absorb. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

open Filter

theorem near_power {d m L : ℕ} (dpos : 0 < d) (big : m^d ≤ L) :
    ∃ z, m ≤ z ∧ z^d ≤ L ∧ L < (z+1)^d := by
  let V := (range (L+1)).filter fun a => a^d ≤ L
  have u : m ∈ V := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow dpos.ne' m).trans big)),big⟩
  let z := V.max' ⟨m,u⟩
  exact ⟨z,le_max' _ _ u,(mem_filter.mp (max'_mem V ⟨m,u⟩)).2,by
    by_contra! h
    have e : z+1 ∈ V := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow dpos.ne' (z+1)).trans h)),h⟩
    exact (Nat.lt_succ_self z).not_ge (le_max' V _ e)⟩

theorem allowance {B D z t : ℕ} (hk : 32 ≤ k) (p : 0 < z) (u : B*D ≤ z)
    (test : t * (z^64)^(k/16) ≤ B^k * k.factorial) (bp : 0 < B) :
    t * D^k * z^k ≤ k.factorial := by
  have b : (B*D*z)^k ≤ (z^64)^(k/16) := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right z u) k).trans ?_
    rw [←sq,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right p (by omega)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos bp k)
  rw [show B^k*(t*D^k*z^k) = t*(B*D*z)^k by simp only [mul_pow]; ac_rfl]
  exact (Nat.mul_le_mul_left _ b).trans test

attribute [local irreducible] amount

theorem log_saving (cost : ℕ → ℕ)
    (test : ∃ B C : ℕ, ∀ k : ℕ, 5 ≤ k → ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*C+1) ≤ width k → cost k * y^(k/16) ≤ B^k * k.factorial) :
    ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop,
      (cost k * D^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b := by
  obtain ⟨B,C,w⟩ := test
  let d := 64*(16*C+1+1)*4
  have p : 0 < d := by unfold d; positivity
  refine ⟨2*d,by positivity,fun D => ?_⟩
  obtain ⟨c,hc⟩ := exists_nat_gt (Real.exp 1)
  let m := (B+1)*D+c+2
  filter_upwards [eventually_ge_atTop (2^(m^d)),eventually_ge_atTop 32] with k l h
  obtain ⟨z,t,a,r⟩ := near_power p (Nat.le_log_of_pow_le (by decide : 1 < 2) l)
  have z2 : 2 ≤ z := by unfold m at t; omega
  have zy : z ≤ z^64 := Nat.le_self_pow (by decide) _
  have lg : 1 ≤ Real.log ((z^64:ℕ) : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < z^64 by omega))).mpr
      (hc.le.trans (by exact_mod_cast (show c ≤ z^64 by unfold m at t; omega)))
  have hr : z^64*(z^64)^(16*C+1) ≤ width k := by
    apply width_large
    rw [←pow_succ',←pow_mul z 64 _,←pow_mul z]
    exact (Nat.pow_le_of_le_log (by omega : k ≠ 0) a).trans (Nat.le_add_right ..)
  have y := allowance (k:=k) (B:=B+1) (D:=D) (z:=z) (t:=cost k) h (by omega)
    (by unfold m at t; omega)
    ((w _ (by omega) _ (z2.trans zy) lg hr).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))) (Nat.succ_pos _)
  have s : Nat.log 2 k ≤ z^(2*d) := by
    rw [pow_mul]
    exact r.le.trans (Nat.pow_le_pow_left (by rw [sq]; exact (show z+1 ≤ 2*z by omega).trans (Nat.mul_le_mul_right z z2) : z+1 ≤ z^2) _)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s k))
  rw [←pow_mul z,mul_comm (2*d) k,pow_mul z,←mul_pow]
  exact Nat.pow_le_pow_left y _

theorem logarithmic :
    ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop,
      (amount k * D^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b := by
  exact log_saving amount finite_amount

end Erdos1189.Grid.Stream
