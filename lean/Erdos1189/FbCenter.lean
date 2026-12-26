import Erdos1189.FbScales
import Erdos1189.FaLists

/-! The centred branch, including a separate bound for its index sets. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

theorem error_count (k : ℕ) (D : Mask) : (errors k D).card ≤ 2^D.card := by
  rw [errors, cube_card]
  calc
    _ ≤ ∏ i ∈ pieces k D, 2^(block k D i).card :=
      prod_le_prod fun i _ => (card_le_card slips_sub).trans (card_powerset _).le
    _ = _ := by rw [prod_pow_eq_pow_sum, blocks_sum]

theorem center_patterns {k : ℕ} {D : Mask} (hk : 5 ≤ k) (big : 2 < width k)
    (sub : D ⊆ Icc 1 (4*k)) :
    (centerKeys k D).card * (errors k D).card ≤ 2^(24*k) := by
  have hc : D.card ≤ 4*k := (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
  have he := (error_count k D).trans (Nat.pow_le_pow_right (by decide) hc)
  have hp : (centerKeys k D).card ≤ 2^(20*k) := by
    rw [centerKeys, cube_card]
    refine (prod_le_pow_card _ _ (2^width k) ?_).trans ?_
    · exact fun i hi => (card_range _).le.trans ((pieces_le hi).trans Nat.lt_two_pow_self.le)
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (key_exp_le hk big sub)
  refine (Nat.mul_le_mul hp he).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem error_bound {k : ℕ} {D : Mask} {e : Piece → Mask}
    (big : 2 < width k) (sub : D ⊆ Icc 1 (4*k)) (he : e ∈ errors k D) :
    4*((pieces k D).biUnion e).card ≤ k := by
  refine (Nat.mul_le_mul_left 4 (exception_bound sub ?_)).trans (error_exp_le big)
  exact fun i hi => (mem_slips.mp (cube_on he i hi)).2

theorem no_divisor_bound {k y : ℕ} {D : Mask} (hk : 5 ≤ k) (hy : 2 ≤ y)
    (hl : 1 ≤ Real.log (y : ℝ)) (hw : y^66 ≤ width k) (sub : D ⊆ Icc 1 (4*k)) :
    4*(D.filter (fun d => ¬ Grid.hasDiv (width k) y d)).card ≤ k := by
  have hy' : 0 < y := by omega
  have yw : y * y^65 ≤ width k := by rw [← pow_succ']; exact hw
  have rw' := (Nat.le_mul_of_pos_left _ hy').trans yw
  have hf := factorial_fits (wide_of_power hy hw).1 (show k ≤ 4*k by omega)
    (by omega) rw'
  have bound := Grid.few_bad sub hy' hl (by decide : 0 < 65) yw hf
  omega

private theorem letter_gain {k y d : ℕ} {e : Piece → Mask} (c : Piece → ℕ)
    (fresh : d ∉ e (tag k d)) (hv : Grid.hasDiv (width k) y d) :
    (letters k c e d).card * y ≤ d := by
  have cap := letters_card_div (c := c) fresh
  have le : y ≤ (tag k d).1 := by
    simp only [tag]
    exact factor_ge (k := k) (d := d) hv
  exact (Nat.mul_le_mul cap le).trans (Nat.div_mul_le_self d _)

/-- At least half the core length earns a factor y, counting unused places. -/
theorem batch_saving {k y : ℕ} {D : Mask} {e : Piece → Mask} (c : Piece → ℕ)
    (hk : 5 ≤ k) (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ)) (hw : y^66 ≤ width k)
    (sub : D ⊆ Icc 1 (4*k)) (size : D.card ≤ edge k) (he : e ∈ errors k D) :
    (batch k D c e).card * y^(k/2) ≤ (4*k)^edge k := by
  let T := D.filter (Grid.hasDiv (width k) y)
  let B := (pieces k D).biUnion e
  let A := T \ B
  obtain ⟨big, yw⟩ := wide_of_power hy hw
  have xy := yw.trans (width_le_box hk big)
  have sa : A ⊆ D := sdiff_subset.trans (filter_subset _ _)
  have length : k/2 ≤ A.card + (edge k - D.card) := by
    have q : T.card + (D.filter (fun d => ¬Grid.hasDiv (width k) y d)).card = D.card :=
      card_filter_add_card_filter_not ..
    have l : T.card ≤ A.card + B.card := card_le_card_sdiff_add_card
    have b : 4*B.card ≤ k := error_bound big sub he
    have s := no_divisor_bound hk hy hl hw sub
    have u : k ≤ edge k := Nat.le_add_right ..
    omega
  have gain (d) (hd : d ∈ A) : (letters k c e d).card*y ≤ 4*k := by
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hd
    obtain ⟨hd, hv⟩ := mem_filter.mp ht
    have fresh : d ∉ e (tag k d) :=
      fun h => hn (mem_biUnion.mpr ⟨tag k d, mem_image_of_mem _ hd, h⟩)
    exact (letter_gain c fresh hv).trans (mem_Icc.mp (sub hd)).2
  have h : (batch k D c e).card * y^A.card ≤ (4*k)^D.card := by
    let V (d : ℕ) := if d ∈ A then y else 1
    have eq : (∏ d ∈ D, V d) = y^A.card := by
      have hh : D.filter (· ∈ A) = A := by ext d; simp; exact fun h => sa h
      unfold V
      rw [← prod_filter, hh, prod_const]
    rw [batch, cube_card, ← eq, ← prod_mul_distrib]
    apply prod_le_pow_card
    intro d hd
    unfold V
    split
    · exact gain d ‹_›
    · rw [mul_one]
      exact (letters_card_le ..).trans (mem_Icc.mp (sub hd)).2
  calc
    _ ≤ (batch k D c e).card * y^(A.card + (edge k - D.card)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) length)
    _ ≤ (4*k)^D.card * (4*k)^(edge k - D.card) := by
      rw [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left xy _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le size]

theorem center_saving {k y : ℕ} {D : Mask} (hk : 5 ≤ k) (hy : 2 ≤ y)
    (hl : 1 ≤ Real.log (y : ℝ)) (hw : y^66 ≤ width k)
    (sub : D ⊆ Icc 1 (4*k)) (size : D.card ≤ edge k) :
    centerVisits k D * y^(k/16) ≤ 2^(24*k) * (4*k)^edge k := by
  have bound (c : Piece → ℕ) :
      (∑ e ∈ errors k D, (batch k D c e).card) * y^(k/16) ≤
      (errors k D).card * (4*k)^edge k := by
    rw [sum_mul]
    have step (e) (he : e ∈ errors k D) :
        (batch k D c e).card * y^(k/16) ≤ (4*k)^edge k :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < y)
        (by omega : k/16 ≤ k/2))).trans (batch_saving c hk hy hl hw sub size he)
    exact (sum_le_sum step).trans (by rw [sum_const, smul_eq_mul])
  rw [centerVisits, sum_mul]
  have h := sum_le_sum (s := centerKeys k D) (fun c _ => bound c)
  rw [sum_const, smul_eq_mul, ← mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_right _ (center_patterns hk (wide_of_power hy hw).1 sub))

end Erdos1189.Fixed
