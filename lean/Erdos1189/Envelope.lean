import Erdos1189.Ranked
/-! Global comparison at the crossing price. The order can include
arbitrary late digits and need not be greedy. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
variable {p t s k n j i : ℕ} {a b d : ℝ}

def gap (k : ℕ) (f : Stream) (n : ℕ) (b : ℝ) :=
  (k : ℝ) - ∑ i ∈ useful (range n) (speed ∘ f) (price k-b), weight (f i)

def InBox (k : ℕ) (f : Stream) (n : ℕ) :=
  (∀ i < n, f i ∈ tags k) ∧ Set.InjOn f (↑(range n)) ∧ bill f n ≤ k

theorem selected_small (h : 0 < k) : ∑ i ∈ selected k, weight i < (k:ℝ) := by
  rw [selected,total_weight (greedy_injective (span_lt h).le)]
  exact_mod_cast span_small h

theorem comes_first (_h : 0 < k) {z : Item} (m : z ∈ tags k) (e : price k < speed z) :
    z ∈ selected k := by
  obtain ⟨i,u,v⟩ := rapid (i:=span k) m e
  exact mem_image.mpr ⟨i,mem_range.mpr u,v⟩

theorem in_selected (h : 0 < k) {z : Item} (m : z ∈ selected k) :
    z ∈ tags k ∧ price k ≤ speed z := by
  obtain ⟨i,l,rfl⟩ := mem_image.mp m
  have t := mem_range.mp l
  exact ⟨greedy_mem (t.trans (span_lt h)),dominates h t.le⟩

theorem deficit {f : Stream} (h : 0 < k) (g : InBox k f n) (l : b ≤ price k) :
    twice k n (weight ∘ f) (worth ∘ f) + b * (gap k f n b)^2 ≤ 2 * J k := by
  rw [J,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine order_bound g.2.1 (fun i a => worth_eq (mem_tags.mp (g.1 i a)).1)
    (fun i _ => weight_nonneg _) ?_ (fun _ _ => weight_nonneg _)
      (selected_small h).le l (fun i v => comes_first h (g.1 i v))
  rw [income_weight]
  exact_mod_cast g.2.2

theorem greedy_exact (h : 0 < k) :
    2 * J k = twice k (span k) (weight ∘ greedy k) (worth ∘ greedy k) +
      price k * ((k:ℝ) - bill (greedy k) (span k))^2 := by
  rw [J,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),←income_weight]
  exact ordered (greedy_injective (span_lt h).le)
    (fun i u => worth_eq (greedy_prime h u.le))
    (fun _ u => dominates h u.le) (fun _ _ t l => greedy_order t (l.trans (span_lt h))) _

theorem at_crossing (h : 0 < k) (l : i ≤ span k) :
    weight (greedy k i) * (((greedy k i).2:ℝ)+1) ≤ radius k := by
  have q := dominates h l
  rw [←rev_radius] at q
  exact unit_budget ((high_exp (greedy_prime h l) (radius_pos h)).mp q) (radius_pos h).le

theorem fee_bound (h : 0 < k) (l : i ≤ span k) : weight (greedy k i) ≤ radius k :=
  (le_mul_of_one_le_right (weight_nonneg _) (by simp : (1:ℝ) ≤ ((greedy k i).2:ℝ)+1)).trans
    (at_crossing h l)

theorem tail_bound (h : 0 < k) :
    (k:ℝ) - bill (greedy k) (span k) ≤ radius k := by
  have g := range_full k
  rw [←succ_span h,step_bill] at g
  apply le_trans _ (fee_bound h le_rfl)
  rw [sub_le_iff_le_add',weight]
  exact_mod_cast g

end
end Erdos1189.Refined
