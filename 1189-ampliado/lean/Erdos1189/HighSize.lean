import Erdos1189.Radius
import Erdos1189.PadLayers
/-! Quantitative estimates for finite high-efficiency families,
by summation over the digit depth and then over the primes. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}

def High (k : ℕ) (d : ℝ) (A : Finset Item) := A ⊆ tags k ∧ A ⊆ basket d

theorem High.cap {A : Finset Item} (h : High k d A) (v : 0 < d) {z : Item} (m : z ∈ A) :
    weight z ≤ d * worth z := by
  obtain ⟨q,t⟩ := (basket_mem v).mp (h.2 m)
  exact (high_exp q v).mp t

theorem High.count {A : Finset Item} (h : High k d A) (v : 0 < d) :
    (A.card : ℝ) ≤ d * Real.log ((k:ℝ)+1) := by
  have t : A ⊆ (range k).biUnion (tray d) := by
    intro z m
    obtain ⟨p,_,u⟩ := mem_tags.mp (h.1 m)
    refine mem_biUnion.mpr ⟨z.2,mem_range.mpr u,tray_mem.mpr ⟨rfl,?_⟩⟩
    exact (mem_band (mul_pos v (tauTerm_pos _)).le).mpr ⟨p,h.cap v m⟩
  have f : (A.card:ℝ) ≤ ∑ j ∈ range k, ((tray d j).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card t).trans card_biUnion_le)
  rw [←sum_tauTerm_eq_log,mul_sum]
  refine f.trans (sum_le_sum fun j _ => ?_)
  exact (Nat.cast_le.mpr (card_image_le (s:=band (d*tauTerm j)))).trans
    (count_band (mul_pos v (tauTerm_pos _)).le)

theorem greedy_high (h : 0 < k) : High k (radius k) (selected k) := by
  refine ⟨fun _ m => (in_selected h m).1,fun i m => ?_⟩
  obtain ⟨t,q⟩ := in_selected h m
  exact (basket_mem (radius_pos h)).mpr ⟨(mem_tags.mp t).1,(rev_radius k).le.trans q⟩

theorem span_bound (h : 0 < k) :
    (span k:ℝ) ≤ radius k * Real.log ((k:ℝ)+1) := by
  have e := (greedy_high h).count (radius_pos h)
  rwa [selected,portfolio,card_image_of_injOn (greedy_injective (span_lt h).le),card_range] at e

end
end Erdos1189.Refined
