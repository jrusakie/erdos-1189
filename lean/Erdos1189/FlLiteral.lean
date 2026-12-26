import Erdos1189.FlVisit
import Erdos1189.FlCenter
import Erdos1189.Path

/-! Lower bound for the literal fixed-list traversal. This concerns
the specified accounting, which includes all trials on every list. -/
namespace Erdos1189.Fixed
open Grid

private theorem load_in_sum {A : Mask} {S : Multiset Mask} (k : ℕ) (h : A ∈ S) :
    load k A ≤ (S.map (load k)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp at h
  | cons D S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    rcases Multiset.mem_cons.mp h with e|m
    · exact e.symm ▸ Nat.le_add_right _ _
    exact (ih m).trans (Nat.le_add_left _ _)

theorem literal_cost {k : ℕ} (l : 5 ≤ k) :
    (k+1).factorial ≤ effort k * (Grid.width k)^k := by
  obtain ⟨A,h,v,c,_⟩ := fixed_returns l
  have visit := fixed_charged l c h
  have billed : centerVisits k A ≤ load k A := by
    rw [load,tracedScan_card]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  have pay : centerVisits k A ≤ effort k := billed.trans (load_in_sum k visit)
  have bound := center_lower k A
  rw [c] at bound
  exact (Grid.raw_assignments v.1.1 c).trans (bound.trans (Nat.mul_le_mul_right _ pay))

end Erdos1189.Fixed
