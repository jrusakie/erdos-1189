import Erdos1189.FcCount

/-! The regular portion is paid by a geometric difference. The
exceptional portion is bounded by the fee at the largest size so far. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

def fund (k q b n : ℕ) := 2^b * (12*(n-q).choose k) + (n+1-k) * Fc.fee k n

theorem Fc.fee_mono {n m : ℕ} (k : ℕ) (e : n ≤ m) : fee k n ≤ fee k m :=
  Nat.mul_le_mul (Nat.add_le_add_right e 2)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ e)) _)

theorem fund_mono {n m : ℕ} (k q b : ℕ) (e : n ≤ m) :
    fund k q b n ≤ fund k q b m :=
  Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _
      (Nat.sub_le_sub_right e q))))
    (Nat.mul_le_mul (by omega) (Fc.fee_mono k e))

theorem fund_step {k q b m : ℕ} {U : Mask} (p : 0 < k) (v : k ≤ U.card)
    (t : 3*U.card ≤ 4*k) (l : m < U.card) (s : Icc 2 b ⊆ U) :
    fund k q b m + cap k q b U ≤ fund k q b U.card := by
  have e : 2*U.card ≤ 3*k := by omega
  have drop := Shell.size_drop p e q
  have cmp := Nat.choose_le_choose k (show m-q ≤ U.card-1-q by omega)
  have pay : (m+1-k) * Fc.fee k m + Fc.fee k U.card ≤ (U.card+1-k) * Fc.fee k U.card := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Fc.fee_mono k l.le)) _).trans ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.add_le_add_left (Fc.cost_bound q s e) _).trans ?_
  rw [fund,fund,add_add_add_comm,← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) pay

end
end Erdos1189.Fixed
