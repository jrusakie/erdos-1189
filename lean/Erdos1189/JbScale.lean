import Erdos1189.HiAnswer

/-! Any fixed geometric rate is available once the stock excess
is small enough. A logarithmic gap then absorbs any fixed power. -/
namespace Erdos1189.Sieved
open Finset Filter Grid
open scoped Classical

private theorem scale_decay {U : Mask} {k j B : ℕ} (r : Room U k) (p : 0 < k)
    (s : B*2*(U.card-k) ≤ k) (t : k ≤ j) (d : ℕ) :
    B^d * (level U (j+d)).card ≤ (level U j).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j+(d+1) = j+d+1 from rfl,pow_succ,mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) ih
    apply Nat.le_of_mul_le_mul_left _ p
    rw [mul_left_comm k B]
    refine (Nat.mul_le_mul_left B (down r (by omega : k ≤ j+d))).trans ?_
    rw [←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ s

private theorem scale_tail (n q : ℕ) :
    ∀ᶠ k : ℕ in atTop, k^n * (layers (Fixed.finalStock k) (Fixed.edge k)).card ≤
      (level (Fixed.finalStock k) (k+q+1)).card := by
  let B := 2^(n+1)
  filter_upwards [room_final,Shell.small_deficit (B*2),Shell.small_deficit 4,
    eventually_ge_atTop (2^(q+2)),eventually_ge_atTop 2] with k r s h big p
  have pos : 0 < k := by omega
  have b : q+2 ≤ Fixed.cutoff k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos.ne').mpr big
  let d := 10 * Fixed.cutoff k - (q+1)
  have ks : k < 2^(Fixed.cutoff k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have le : k ≤ 2^d := ks.le.trans (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have powb : k^n * 2 ≤ B^d := calc
    _ ≤ k^n * k := Nat.mul_le_mul_left _ p
    _ = k^(n+1) := (pow_succ _ _).symm
    _ ≤ (2^d)^(n+1) := Nat.pow_le_pow_left le _
    _ = B^d := by rw [←pow_mul,Nat.mul_comm d,pow_mul]
  have high := scale_decay r pos s.le (by omega : k ≤ k+q+1) d
  rw [show k+q+1+d = Fixed.edge k by unfold d Fixed.edge; omega] at high
  have bound := layers_size r pos h.le (show k ≤ Fixed.edge k from Nat.le_add_right ..)
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ powb).trans high

private theorem scale_sum {a k C L F N T : ℕ} (u : k^(a+4) ≤ F*N) (v : k^(a+4) * T ≤ N) :
    C * (L * k^a * (28*k^4 + 25*k^4*T)) ≤ C * L * (28*F + 25) * N := by
  calc
    _ = C * L * (28 * k^(a+4) + 25 * (k^(a+4) * T)) := by rw [pow_add]; ring
    _ ≤ C * L * (28 * (F * N) + 25 * N) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ u) (Nat.mul_le_mul_left _ v))
    _ = C * L * (28*F+25) * N := by rw [mul_assoc (C*L),add_mul,mul_assoc 28]

theorem negligible_failed (a q m L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * k^a *
      (28*k^4 + 25*k^4 * (layers (Fixed.finalStock k) (Fixed.edge k)).card) <
      (live (Fixed.finalStock k) (k+q) m).card := by
  obtain ⟨r,C,c⟩ := live_compare q m
  let d := a+4
  let F := 2^d * d.factorial
  filter_upwards [c,room_final,Hd.headroom (r+1+d),scale_tail d r,
    level_small r (C*L*(28*F+25))] with k cmp room space tail step
  rw [←Nat.add_assoc,←Nat.add_assoc] at space
  have base := Hd.free (q:=r+1) (d:=d) room (stable_stock _) space
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le C)
  exact (scale_sum (a:=a) (C:=C) (L:=L) base tail).trans_lt (step.trans_le cmp)

end Erdos1189.Sieved
