import Erdos1189.FdData

/-! Arithmetic cuts in a fixed list.  The first left side that reaches
the threshold gives a centre unless its complement is also large. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

theorem factor_mem (k d : ℕ) :
    factor k d ∈ (Icc 1 (width k)).filter (· ∣ d) := by
  have h : ((Icc 1 (width k)).filter (· ∣ d)).Nonempty :=
    ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (by decide : 1 ≤ 2).trans
      (le_max_left _ _)⟩, one_dvd _⟩⟩
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup _ h id
  change factor k d = t at he
  exact he.symm ▸ ht

theorem pieces_pos {k : ℕ} {D : Mask} {i : Piece} (h : i ∈ pieces k D) :
    0 < i.1 := by
  obtain ⟨d, _, rfl⟩ := mem_image.mp h
  exact (mem_Icc.mp (mem_filter.mp (factor_mem k d)).1).1

theorem pieces_dvd {k : ℕ} {D : Mask} {i : Piece} {d : ℕ} (h : d ∈ block k D i) :
    i.1 ∣ d := by
  rw [← (mem_filter.mp h).2]
  exact (mem_filter.mp (factor_mem k d)).2

private theorem residue_exists (A : Mask) (a : Grid.Choice) (p T : ℕ)
    (hp : 0 < p) (hT : 0 < T)
    (hf : ∀ r ≤ p, T ≤ (smallSide A a p r).card →
        (A \ smallSide A a p r).card < T) :
    ∃ c < p, (A.filter fun d => a d % p ≠ c).card ≤ 2*(T-1) := by
  by_cases h : T ≤ A.card
  · have he : smallSide A a p p = A := by
      exact filter_true_of_mem fun d _ => Nat.mod_lt _ hp
    have hex : ∃ r, T ≤ (smallSide A a p r).card := ⟨p, he.symm ▸ h⟩
    let r := Nat.find hex
    have hr : r ≤ p := Nat.find_min' hex (by rw [he]; exact h)
    have hl : T ≤ (smallSide A a p r).card := Nat.find_spec hex
    have hpos : 0 < r := by
      by_contra! h0
      have hz : r = 0 := by omega
      simp [hz, smallSide] at hl
      omega
    have hleft : (smallSide A a p (r-1)).card < T :=
      lt_of_not_ge (Nat.find_min hex (show r - 1 < r by omega))
    have hright := hf r hr hl
    refine ⟨r - 1, by omega, ?_⟩
    have hsub : (A.filter fun d => a d % p ≠ r-1) ⊆
        smallSide A a p (r-1) ∪ (A \ smallSide A a p r) := by
      intro d hd
      obtain ⟨hd, hn⟩ := mem_filter.mp hd
      by_cases hl' : a d % p < r-1
      · exact mem_union_left _ (mem_filter.mpr ⟨hd, hl'⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hd, fun h' => by
          have hr' : a d % p < r := (mem_filter.mp h').2
          omega⟩)
    exact (card_le_card hsub).trans ((card_union_le ..).trans (by omega))
  · exact ⟨0, hp, (card_filter_le ..).trans (by omega)⟩

theorem dichotomy (k : ℕ) (D : Mask) (a : Grid.Choice) :
    (∃ c, center k D c a) ∨ fork k D a := by
  by_cases hf : fork k D a
  · exact Or.inr hf
  left
  have pick (i : Piece) (hi : i ∈ pieces k D) :
      ∃ c < i.1, ((block k D i).filter fun d => a d % i.1 ≠ c).card ≤
        2*(threshold k - 1) := by
    refine residue_exists _ _ _ _ (pieces_pos hi) (Nat.le_add_right 1 _) ?_
    intro r hr hl
    exact lt_of_not_ge fun hh => hf ⟨i, hi, r, mem_range.mpr (by omega), hl, hh⟩
  refine ⟨fun i => if hi : i ∈ pieces k D then (pick i hi).choose else 0, ?_⟩
  intro i hi
  simp only [hi, ↓reduceDIte]
  exact (pick i hi).choose_spec

end Erdos1189.Fixed
