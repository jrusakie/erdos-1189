import Erdos1189.Dimensions
import Mathlib.Data.Nat.Sqrt

/-! Exact filling using two integer square roots. -/
namespace Erdos1189.Supply

/-- Writing t=floor sqrt((s+1)^2-r-1) handles both endpoints
of an interval between consecutive squares. -/
theorem fill (r s : ℕ) (lo : s^2 ≤ r) (hi : r < (s+1)^2) (two : 2 ≤ s) :
    ∃ t δ : ℕ, t^2 ≤ 2*s ∧ δ ≤ 2*t ∧ r = (s-t)*(s+2+t) + δ := by
  let e := (s+1)^2 - r - 1
  let t := e.sqrt
  have a : t^2 ≤ e := Nat.sqrt_le' _
  have b : e < (t+1)^2 := Nat.lt_succ_sqrt' _
  have be : e ≤ 2*s := by
    unfold e
    rw [show (s+1)^2 = s^2 + 2*s+1 by ring]
    omega
  have ts : t ≤ s :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (a.trans (be.trans
      (by rw [sq]; exact Nat.mul_le_mul_right _ two)))
  have eq : (s-t)*(s+2+t) + (t+1)^2 = (s+1)^2 := by
    generalize hu : s - t = u
    have hs : s = u+t := by omega
    rw [hs]
    ring
  have step : (t+1)^2 = t^2+2*t+1 := by ring
  have er : e + r + 1 = (s+1)^2 := by unfold e; omega
  exact ⟨t,r - (s-t)*(s+2+t),a.trans be,by omega,by omega⟩

theorem tune {n k A : ℕ} (hn : Rich n) (low : n^199 ≤ k) (high : 40000^2*k ≤ n^200)
    (aux : A ≤ n^151) :
    ∃ x y δ, Allowed n x ∧ Allowed n y ∧ δ < n^51 ∧ k = A + x*y + δ := by
  let r := k-A
  let s := r.sqrt
  have large := hn.large
  have lo : n^98 ≤ s := by
    apply Nat.le_sqrt.mpr
    rw [← pow_add]
    have := hn.pow (by decide : 151 ≤ 98+98)
    have := hn.absorb (by omega : 2 ≤ n) (by decide : 98+98 < 199)
    unfold r
    omega
  have hi : 40000*s ≤ n^100 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_left _ ((Nat.sqrt_le' r).trans (Nat.sub_le _ _))).trans high
  have two : 2 ≤ n^98 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨t,δ,tb,db,eq⟩ := fill r s (Nat.sqrt_le' _) (Nat.lt_succ_sqrt' _) (two.trans lo)
  have st : t ≤ 2*n^50 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    change t^2 ≤ 4*n^100
    omega
  have z := hn.pow (by decide : 50 ≤ 75)
  have w := hn.absorb (by omega : 4 ≤ n) (by decide : 75 < 98)
  have p := hn.absorb (by omega : 5 ≤ n) (by decide : 50 < 51)
  have y := pow_pos hn.positive 50
  have := hn.pow (by decide : 151 ≤ 199)
  refine ⟨s-t,s+2+t,δ,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  all_goals unfold r at eq
  all_goals omega

end Erdos1189.Supply
