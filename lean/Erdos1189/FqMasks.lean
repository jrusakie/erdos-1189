import Erdos1189.FqFront

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

open Filter

variable {k x n j q L : ℕ} {S A D H : Mask} {c : Piece → ℕ}
    {a : Grid.Choice} {o : Option ℕ}

open Shell Transport Direct

/-! These sets are for bounding the work only. Even the *whole*
upper tail inside every list reaching the flag pass is small.
One may include all lists meeting every transversal of winners
with at most q labels, whether the list itself wins or loses. -/

def viable (q : ℕ) (D : Mask) :=
  ∀ F : Mask, F.card ≤ q → Disjoint D F → avoids F

def maskBound (k q : ℕ) :=
  ((safeRun k).2.toFinset.filter (viable q)).biUnion (fun D => endpoints k D)

theorem wins_viable (h : IsCoveringSet D) (q : ℕ) : viable q D :=
  fun _ _ g => ⟨D,h,g⟩

theorem flag_mask (l : 5 ≤ k) (t : D ∈ (safeRun k).2)
    (y : ready k D (range (period D))) (s : A ⊆ D) (m : k ≤ A.card) (q : ℕ) :
    A ∈ maskBound k q := by
  have v := t
  rw [run_same] at v
  have g := (fixed_inside l v).1
  have w := (ready_wins (fun i a => Hull.valid _ _ (g a))).mp y
  exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr t,wins_viable w q⟩,
    mem_filter.mpr ⟨mem_powerset.mpr s,m⟩⟩

theorem at_risk {b : ℕ} (p : Short (q+1) b) (e : b ≤ cutoff k)
    (l : 5 ≤ k) (t : D ∈ (safeRun k).2) (m : k ≤ D.card)
    (y : viable q D) : q+1 ≤ (Icc 2 b \ D).card := by
  let F := Icc 2 b \ D
  by_contra! h
  have x : F.card ≤ q := Nat.le_of_lt_succ h
  obtain ⟨G,w,j⟩ := y F x (disjoint_left.mpr fun _ d g => (mem_sdiff.mp g).2 d)
  have s := t
  rw [run_same] at s
  have c := (fixed_inside l s).1
  have valid : ∀ i ∈ D, 1 < i := fun _ a => Hull.valid _ _ (c a)
  have u : IsCoveringSet (G ∪ D) := extend_cover w
    (fun i a => (mem_union.mp a).elim (w.1 i) (valid i)) subset_union_left
  obtain ⟨B,hB,r,g⟩ := p _ u (lt_of_le_of_lt (card_le_card
    (sdiff_subset_sdiff Subset.rfl subset_union_right)) h)
  apply failed_front l t m
  refine extend_cover hB (fun i z => valid _ (mem_inter.mp z).1)
    (subset_inter ?_ (g.trans (Icc_subset_Icc_right e)))
  intro d a
  rcases mem_union.mp (r a) with hG|hd
  · exact Classical.byContradiction fun n => disjoint_left.mp j hG (mem_sdiff.mpr ⟨g a,n⟩)
  exact hd

theorem masks_saving (q L : ℕ) : ∀ᶠ k : ℕ in atTop,
    L*(maskBound k q).card < (stock k-q).choose k := by
  obtain ⟨b,_,h⟩ := short_exists (q+1)
  filter_upwards [high_small threshold_small q b L, small_deficit 3,
    cutoff_large b, eventually_ge_atTop 5, eventually_ge_atTop (12+b*(b+1))]
    with k a t e l d
  have sub : maskBound k q ⊆ Fc.regular k (q+1) b (finalStock k) := by
    intro A r
    obtain ⟨D,g,v⟩ := mem_biUnion.mp r
    obtain ⟨m,y⟩ := mem_filter.mp g
    obtain ⟨s,c⟩ := mem_filter.mp v
    have z := mem_powerset.mp s
    have u := Multiset.mem_toFinset.mp m
    have w := at_risk h e l u (c.trans (card_le_card z)) y
    rw [run_same] at u
    exact regular_mem (z.trans (fixed_inside l u).1) c
      (w.trans (card_le_card (sdiff_subset_sdiff Subset.rfl z)))
  have sm : Icc 2 b ⊆ finalStock k :=
    small_in_pool (d.trans (le_trans (Nat.le_succ k) (size_lower (Dense.answer_least l).1)))
  have u : 2*(finalStock k).card ≤ 3*k := by
    change 2*stock k ≤ 3*k
    omega
  have v := (card_le_card sub).trans (regular_card sm u (q+1))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (v.trans (Nat.le_add_right ..)))
    (a k le_rfl (by omega) (Nat.le_add_right ..))

end
end Erdos1189.Fixed
