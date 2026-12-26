import Erdos1189.FpWalk

/-! All matching calls, across all heights, with the size-equality
shortcut. The scan trace and returned answer are unchanged. -/
namespace Erdos1189.Fixed
open Filter Shell
noncomputable section

def matchingRun (k : ℕ) : Report × ℕ :=
  if 5 ≤ k then Fp.countedLoop scan k (3 * 2^(k-3)) 1 else ((none,0),0)

def matchingCost (k : ℕ) := (matchingRun k).2

theorem matchingRun_eq (k : ℕ) : (matchingRun k).1 = fixedRun k := by
  rw [matchingRun,fixedRun]
  split
  · exact Fp.countedLoop_eq ..
  · rfl

theorem matching_bill {k q b : ℕ} (p : Short q b) (e : b ≤ cutoff k) (l : 5 ≤ k)
    (d : 12+b*(b+1) ≤ k) (t : 3*stock k ≤ 4*k) :
    matchingCost k ≤ 8 * fund k q b (stock k) := by
  rw [matchingCost,matchingRun,ite_eq_left l]
  have v := (Dense.answer_least l).1
  exact le_trans (Nat.le_add_left _ _)
    (Fp.loop_pay p e scan_ok l v d t (le_trans (by omega : 1 ≤ k+1) (Grid.size_lower v)) _)

/-- The joint count includes all scanned lists with repetition
and all calls made in the binary matching subdivisions. -/
theorem matching_and_scans (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * (matchingCost k + (fixedRun k).2.card) <
      (Shell.stock k-q).choose k := by
  obtain ⟨b,_,h⟩ := short_exists (q+1)
  filter_upwards [fund_small q b (L*9),small_deficit 3,eventually_ge_atTop 5,
    eventually_ge_atTop (12+b*(b+1)),eventually_ge_atTop (2^b)] with k y r l d p
  have e : b ≤ cutoff k := Nat.le_log_of_pow_le (by decide : 1 < 2) p
  have g : 3*stock k ≤ 4*k := by omega
  have a := Nat.add_le_add (matching_bill h e l d g) (fixed_bill h e l d g)
  rw [mul_assoc] at y
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (a.trans (by omega))) y

theorem matching_saving (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L*matchingCost k < (Shell.stock k-q).choose k := by
  filter_upwards [matching_and_scans q L] with k h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) h

end
end Erdos1189.Fixed
