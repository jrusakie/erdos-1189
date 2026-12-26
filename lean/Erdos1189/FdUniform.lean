import Erdos1189.FdHeavy

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

variable {i j L : ℕ}

/-! No optimization or intermediate fixed-list scan hides a traversal
of even one whole layer of sizes 2 through k, asymptotically. -/

theorem upper_tail (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ j ≤ k, 3*k ≤ 3*j+threshold k →
      L*(tailSets k j).card < (stock k-q).choose j := by
  obtain ⟨b,_,h⟩ := short_exists (q+1)
  filter_upwards [high_small threshold_small q b L,final_range,small_deficit 3,
    threshold_small 200,cutoff_small 40,cutoff_large b,eventually_ge_atTop 5,
    eventually_ge_atTop (12+b*(b+1))] with k a s t y r e l d
  intro j u v
  have sm : Icc 2 b ⊆ finalStock k :=
    small_in_pool (d.trans (le_trans (Nat.le_succ k) (size_lower (Dense.answer_least l).1)))
  have h₁ : 2*(finalStock k).card ≤ 3*j := by
    change 2*stock k ≤ 3*j
    omega
  have pay := heavy_bound h e l d (by omega) s r y v
  have bound := Nat.add_le_add (regular_card sm h₁ (q+1)) pay
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _
    ((card_le_card (tail_split l (q+1) b j)).trans ((card_union_le _ _).trans bound)))
    (a j u (by omega) v)

theorem top_saving (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L*(tailSets k k).card < (stock k-q).choose k := by
  filter_upwards [upper_tail q L] with k a
  exact a k le_rfl (Nat.le_add_right ..)

theorem uniform_saving (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ k →
      L*(rankSets k j).card < (stock k-q).choose j := by
  filter_upwards [lower_ranks q L,middle_ranks q L,upper_tail q L] with k a b c
  intro j g d
  rcases le_total (4*j) (stock k) with l|l
  · exact a _ g l
  rcases le_total (3*j+threshold k) (3*k) with y|y
  · exact b _ l y
  have u : rankSets k j ⊆ tailSets k j := by
    intro A m
    obtain ⟨h,z⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨h,z.ge⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card u)) (c _ d y)

end
end Erdos1189.Fixed
