import Erdos1189.FdKind
import Erdos1189.FjLocal
import Erdos1189.FkLow
import Erdos1189.FhMiddle

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

variable {i j L : ℕ}

/-! Distinct label sets over all heights, *including* those visited
inside a scan, even for partial assignments and deletion checks. -/
def supports (k : ℕ) : Finset Mask := (fixedRun k).2.toFinset.biUnion (footprint k)
def rankSets (k j : ℕ) : Finset Mask := (supports k).filter (fun A => A.card = j)
def tailSets (k j : ℕ) : Finset Mask := (supports k).filter (fun A => j ≤ A.card)

theorem support_source (a : A ∈ supports k) :
    ∃ D ∈ (fixedRun k).2, A ∈ outline k D := by
  obtain ⟨D,s,g⟩ := mem_biUnion.mp a
  exact ⟨D,Multiset.mem_toFinset.mp s,footprint_subset k D g⟩

theorem support_total : ∀ᶠ k : ℕ in atTop, (supports k).card ≤ midCost k := by
  filter_upwards [final_range, fixed_saving 0 1, eventually_ge_atTop 5] with k r s l
  simp only [one_mul,Nat.sub_zero] at s
  have g : (fixedRun k).2.toFinset.card ≤ (stock k).choose k :=
    (Multiset.toFinset_card_le _).trans s.le
  rw [supports,midCost,mul_assoc]
  refine (Fj.union_bound (N:=(stock k+2)^8 * 2^(64*threshold k)) ?_).trans
    (Nat.mul_le_mul_right _ g)
  intro D h
  have u := (fixed_inside l (Multiset.mem_toFinset.mp h)).1
  exact (card_le_card (footprint_subset k D)).trans (outline_card (u.trans r) (card_le_card u))

theorem support_subexponential {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((supports k).card : ℝ) < Real.exp (ε * k) := by
  filter_upwards [support_total,mid_subexponential p] with k h u
  exact lt_of_le_of_lt (by exact_mod_cast h) u

theorem lower_ranks (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2 ≤ j → 4*j ≤ stock k →
      L*(rankSets k j).card < (stock k-q).choose j := by
  filter_upwards [low_small threshold_small q L,final_range,small_deficit 3,
    threshold_small 200,eventually_ge_atTop 5] with k a s t y l
  intro j u v
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _
    (low_bound (k:=k) (U:=finalStock k) rfl s ?_ y u v ?_)) (a _ u v)
  · change 3*stock k ≤ 4*k
    omega
  · intro A h
    obtain ⟨z,c⟩ := mem_filter.mp h
    obtain ⟨D,m,r⟩ := support_source z
    obtain ⟨b,_,g⟩ := fixed_inside l m
    exact ⟨c,D,b,g,r⟩

theorem middle_ranks (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, stock k ≤ 4*j → 3*j+threshold k ≤ 3*k →
      L*(rankSets k j).card < (stock k-q).choose j := by
  filter_upwards [mid_small q L,support_total] with k a s
  intro j h g
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((card_filter_le _ _).trans s)) (a _ h g)

end
end Erdos1189.Fixed
