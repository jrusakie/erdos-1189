import Erdos1189.HeLift
import Erdos1189.HbRoom

/-! Payment of all stable lists which omit q small labels. The
constant depends only on the fixed small interval. -/
namespace Erdos1189.Sieved
open Finset Filter Grid Shell
open scoped Classical

theorem charged_pay (q b : ℕ) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop,
      (∑ D ∈ charged k q b (Fixed.finalStock k), Fixed.Fc.charge k D) ≤
        C * (level (Fixed.finalStock k) (k+q)).card := by
  let w := 12+b*(b+1)
  let W := Hull.stockAt w
  have st : Stable W := stable_stock w
  have low : Icc 2 b ⊆ W := small_in_pool le_rfl
  refine ⟨2^W.card * 6,?_⟩
  filter_upwards [room_final,small_deficit 4,eventually_ge_atTop w,eventually_ge_atTop 5]
    with k room slim big l
  have sub : W ⊆ Fixed.finalStock k :=
    pool_mono (big.trans ((Nat.le_succ k).trans (size_lower (Dense.answer_least l).1)))
  have gap : 4*((Fixed.finalStock k).card-k) ≤ k := slim.le
  have bill := layers_pay room (by omega) gap (Nat.le_add_right k q)
  rw [mul_assoc]
  exact (He.lifted k q st low sub).trans (Nat.mul_le_mul_left _ bill)

end Erdos1189.Sieved
