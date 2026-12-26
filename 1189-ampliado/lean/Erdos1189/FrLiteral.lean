import Erdos1189.FrCube
import Erdos1189.FqRun
import Erdos1189.FlLiteral
import Erdos1189.FhScale

/-! The successful k-list incurs a full first pass. The independent
middle-third choices survive both the running counters and pair pruning. -/
namespace Erdos1189.Fixed
open Finset Filter Grid
open scoped Classical

namespace Fr

theorem quota_eventually :
    ∀ᶠ k : ℕ in atTop, 6*width k ≤ 2*(threshold k-1) := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2^(3^4)),cutoff_small 48]
    with k hk hb hs
  have hw : 3 ≤ width k := width_large (hb.trans (Nat.le_add_right ..))
  have cap : width k+1 ≤ 16*cutoff k :=
    (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans (width_cutoff hw hk)
  omega

private theorem load_in_sum {A : Mask} {S : Multiset Mask} (k : ℕ) (h : A ∈ S) :
    safeLoad k A ≤ (S.map (safeLoad k)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp at h
  | cons D S ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    rcases Multiset.mem_cons.mp h with e|m
    · exact e.symm ▸ Nat.le_add_right _ _
    exact (ih m).trans (Nat.le_add_left _ _)

theorem billed {k : ℕ} {D : Mask} (m : D ∈ (safeRun k).2) :
    (safeMarks k D (fun _ => 0)).card ≤ safeEffort k := by
  have h : (safeMarks k D (fun _ => 0)).card ≤
      ∑ c ∈ centerKeys k D, (safeMarks k D c).card :=
    single_le_sum (f := fun c => (safeMarks k D c).card) (fun _ _ => Nat.zero_le _)
      (zero_key k D)
  refine le_trans ?_ (load_in_sum k m)
  exact (h.trans (Nat.le_add_right _ (forkVisits k D))).trans (Nat.le_add_right _ _)

theorem literal {k : ℕ} (l : 5 ≤ k) (s : 6*width k ≤ 2*(threshold k-1)) :
    (k+1).factorial ≤ safeEffort k * (12*width k)^k := by
  obtain ⟨A,h,v,c,_⟩ := fixed_returns l
  have visit : A ∈ (safeRun k).2 := by
    rw [run_same]
    exact fixed_charged l c h
  have cost := band_product s v.1.1
  rw [c] at cost
  exact (Grid.raw_assignments v.1.1 c).trans (cost.trans (Nat.mul_le_mul_right _ (billed visit)))

end Fr

theorem safe_literal :
    ∀ᶠ k : ℕ in atTop, (k+1).factorial ≤ safeEffort k * (12*Grid.width k)^k := by
  filter_upwards [eventually_ge_atTop 5,Fr.quota_eventually] with k l s
  exact Fr.literal l s

end Erdos1189.Fixed
