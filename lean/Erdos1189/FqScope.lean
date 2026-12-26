import Erdos1189.FqRun

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

open Filter

variable {k x n j q L : ℕ} {S A D H : Mask} {c : Piece → ℕ}
    {a : Grid.Choice} {o : Option ℕ}

/-! The prefixes of every center trial are included, even on a
branch which is cut off before reaching its last label. -/

def safeFootprint (k : ℕ) (D : Mask) :=
  let forks := (Walk.forks k D (range (period D))).visits
  (prefixes D ∪ forks.toFinset.biUnion (Visit.supports k D)).biUnion singles

def safeSupports (k : ℕ) := (safeRun k).2.toFinset.biUnion (safeFootprint k)

theorem centers_exist (k : ℕ) (D H : Mask) (pos : ∀ i ∈ D, 0 < i) :
    ∃ v ∈ (Walk.centers k D H).visits, Visit.supports k D v = prefixes D := by
  let c := narrow (pieces k D) (fun _ => (0 : ℕ))
  have hc : c ∈ centerKeys k D := narrow_mem fun _ hi => mem_range.mpr (pieces_pos hi)
  obtain ⟨a,t⟩ := Fm.generate_nonempty pos hc
    (ds:=D.sort (· ≤ ·)) (by simp) (fun _ => 2 * (threshold k - 1))
  have m : a ∈ valMarks k D c := t
  rw [valMarks_eq] at m
  obtain ⟨e,j,r⟩ := mem_biUnion.mp m
  refine ⟨.centered c e a,?_,rfl⟩
  simp only [Walk.centers,Walk.loop,Walk.trial,Multiset.mem_sum,Multiset.mem_singleton]
  exact ⟨c,hc,e,j,a,r,rfl⟩

theorem safe_foot (pos : ∀ i ∈ D, 0 < i) : safeFootprint k D ⊆ footprint k D := by
  intro A h
  obtain ⟨B,m,u⟩ := mem_biUnion.mp h
  refine mem_footprint.mpr ⟨B,u,.inr ?_⟩
  rcases mem_union.mp m with y|y
  · obtain ⟨v,a,q⟩ := centers_exist k D (range (period D)) pos
    exact ⟨v,Multiset.mem_add.mpr (.inl a),q.symm ▸ y⟩
  obtain ⟨v,t,r⟩ := mem_biUnion.mp y
  exact ⟨v,Multiset.mem_add.mpr (.inr (Multiset.mem_toFinset.mp t)),r⟩

theorem safe_subset (l : 5 ≤ k) : safeSupports k ⊆ supports k := by
  rw [safeSupports,run_same]
  intro A h
  obtain ⟨D,s,r⟩ := mem_biUnion.mp h
  obtain ⟨t,_,_⟩ := fixed_inside l (Multiset.mem_toFinset.mp s)
  have p := fun i m => Nat.zero_lt_one.trans (Shell.Hull.valid _ i (t m))
  exact mem_biUnion.mpr ⟨D,s,safe_foot p r⟩

theorem safe_subexponential {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((safeSupports k).card : ℝ) < Real.exp (ε * k) := by
  filter_upwards [support_subexponential p,eventually_ge_atTop 5] with k a l
  exact lt_of_le_of_lt (by exact_mod_cast card_le_card (safe_subset l)) a

theorem safe_uniform (q L : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ k →
    L*((safeSupports k).filter (fun A => A.card = j)).card < (Shell.stock k-q).choose j := by
  filter_upwards [uniform_saving q L,eventually_ge_atTop 5] with k a l
  intro j u w
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ (safe_subset l)))) (a j u w)

theorem safe_top (q L : ℕ) : ∀ᶠ k : ℕ in atTop,
    L*((safeSupports k).filter (fun A => k ≤ A.card)).card < (Shell.stock k-q).choose k := by
  filter_upwards [top_saving q L,eventually_ge_atTop 5] with k a l
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _
    (card_le_card (filter_subset_filter _ (safe_subset l)))) a

end
end Erdos1189.Fixed
