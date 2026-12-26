import Erdos1189.JeAnswer
import Erdos1189.JfAll
import Erdos1189.JbScale

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

open Filter

theorem failed_bound (l : 5 ≤ k) (s : finalStock k ⊆ Icc 1 (4*k)) :
    (search k).2 ≤ 28*k^4 + 25*k^4 * (layers (finalStock k) (Fixed.edge k)).card := by
  have c : (finalStock k).card ≤ 4*k := by
    have := card_le_card s
    rw [Nat.card_Icc] at this
    omega
  rw [search,ite_eq_left l,Rapid.test_eq]
  refine (total_miss Gc.test_ok l (Dense.answer_least l).1
    (U:=finalStock k) rfl _).trans ?_
  exact Nat.add_le_add (overhead_fee l c (Fo.height_upper l s))
    (Nat.mul_le_mul_right _ (square_fee l c))

/-- The subcount of unsuccessful probes of lists of size at least k
remains negligible even after multiplication by any fixed power of k. -/
theorem failed_saving (a q m L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * k^a * (search k).2 < (live (finalStock k) (k+q) m).card := by
  filter_upwards [eventually_ge_atTop 5,final_range,negligible_failed a q m L] with k l s u
  exact (Nat.mul_le_mul_left _ (failed_bound l s)).trans_lt u

end Pruned

end Erdos1189.Sieved
