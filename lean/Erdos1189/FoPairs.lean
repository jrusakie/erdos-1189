import Erdos1189.FdKind

/-! Pair avoidance forces a positive density of missing labels.
Compare with the optimal pool at one eighth of the requested size.
Each missing label can account for at most itself and its half. -/
namespace Erdos1189.Fixed
open Finset Filter Grid Shell
open scoped Classical
noncomputable section

namespace Fo

variable {x y d k : ℕ} {A : Mask}

theorem double_mem (h : d ∈ Hull.stockAt x) (l : 2*x ≤ y) : 2*d ∈ Hull.stockAt y := by
  rw [Hull.stock_eq,Hull.mem_labels] at h ⊢
  obtain ⟨a,b,c,t⟩ := h
  refine ⟨by omega,by omega,by omega,?_⟩
  intro p hp j hj z
  by_cases e : p = 2
  · subst p
    cases j with
    | zero => omega
    | succ j =>
      by_cases small : j = 0
      · subst j
        rw [zero_add,pow_one]
        omega
      rw [pow_succ'] at z ⊢
      have u := t 2 hp j (by omega) ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp z)
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 2 u).trans l
  have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr e).pow_left j
  exact (t p hp j hj (cop.dvd_of_dvd_mul_left z)).trans (by omega)

theorem loss (l : 2*x ≤ y) (avoid : ∀ d ∈ A, 3 ≤ d → 2*d ∉ A) :
    (Hull.stockAt x).card ≤ 1 + 2*(Hull.stockAt y \ A).card := by
  let U := Hull.stockAt y \ A
  have sub : Hull.stockAt x ⊆ insert 2 (U ∪ U.image (· / 2)) := by
    intro d hd
    by_cases small : d = 2
    · exact mem_insert.mpr (.inl small)
    refine mem_insert.mpr (.inr ?_)
    by_cases e : d ∈ A
    · have ge := Hull.valid x d hd
      exact mem_union_right _ (mem_image.mpr
        ⟨2*d,mem_sdiff.mpr ⟨double_mem hd l,avoid d e (by omega)⟩,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨pool_mono (by omega) hd,e⟩)
  have pay := (card_le_card sub).trans (card_insert_le _ _)
  have u := card_union_le U (U.image (· / 2))
  have v : (U.image (· / 2)).card ≤ U.card := card_image_le
  change _ ≤ 1 + 2*U.card
  omega

theorem height_upper (hk : 5 ≤ k) (s : finalStock k ⊆ Icc 1 (4*k)) :
    (erdos_1189.parts.ii.answer k).1 ≤ 4*k := by
  obtain ⟨S,h,_,e⟩ := (Dense.answer_least hk).1
  exact (mem_Icc.mp (s (Hull.covers h e.2 e.1))).2

end Fo

theorem pair_gap_strong : ∀ᶠ k : ℕ in atTop, ∀ A : Mask, A ⊆ finalStock k →
    (∀ d ∈ A, 3 ≤ d → 2*d ∉ A) → A.card + A.card/100 < k := by
  obtain ⟨n,r⟩ := eventually_atTop.mp final_range
  filter_upwards [eventually_ge_atTop (8*n),eventually_ge_atTop 40,
    small_deficit 1000] with k u v w
  intro A s avoid
  have y := size_lower (Dense.answer_least (by omega : 5 ≤ k)).1
  have x := Fo.height_upper (by omega : 5 ≤ k/8) (r _ (by omega))
  have l : 2*(erdos_1189.parts.ii.answer (k/8)).1 ≤ (erdos_1189.parts.ii.answer k).1 :=
    by omega
  have gap : k/8 ≤ 1 + 2*(finalStock k \ A).card :=
    (final_size (by omega : 5 ≤ k/8)).trans (Fo.loss l avoid)
  rw [card_sdiff_of_subset s] at gap
  change 1000*((finalStock k).card-k) < k at w
  omega

theorem pair_gap : ∀ᶠ k : ℕ in atTop, ∀ A : Mask, A ⊆ finalStock k →
    (∀ d ∈ A, 3 ≤ d → 2*d ∉ A) → A.card < k := by
  filter_upwards [pair_gap_strong] with k h A sub avoid
  exact lt_of_le_of_lt (Nat.le_add_right _ _) (h A sub avoid)

end
end Erdos1189.Fixed
