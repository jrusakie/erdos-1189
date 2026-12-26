import Erdos1189.FbSplit

/-! Ranks and blocks are computed in the full interval, not renumbered when
passing to a sublist. The ranks of one divisor form an initial segment. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

theorem batch_pos (k : ℕ) : 0 < 64 * threshold k :=
  Nat.mul_pos (by decide) (Nat.le_add_right 1 _)

theorem pieces_le {k : ℕ} {D : Mask} {i : Piece} (h : i ∈ pieces k D) :
    i.1 ≤ width k := by
  obtain ⟨d, _, rfl⟩ := mem_image.mp h
  exact (mem_Icc.mp (mem_filter.mp (factor_mem k d)).1).2

theorem block_mono {k : ℕ} {D E : Mask} {i : Piece} (h : D ⊆ E) :
    block k D i ⊆ block k E i := filter_subset_filter _ h

theorem block_disjoint (k : ℕ) (D : Mask) (S : Finset Piece) :
    (↑S : Set Piece).PairwiseDisjoint (block k D) := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ h g =>
    ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)

theorem block_cover (k : ℕ) (D : Mask) :
    (pieces k D).biUnion (block k D) = D := by
  ext d
  constructor
  · intro h
    obtain ⟨_, _, hd⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hd).1
  · intro h
    exact mem_biUnion.mpr ⟨tag k d, mem_image_of_mem _ h, mem_filter.mpr ⟨h, rfl⟩⟩

theorem blocks_sum (k : ℕ) (D : Mask) :
    ∑ i ∈ pieces k D, (block k D i).card = D.card := by
  rw [← card_biUnion (block_disjoint ..), block_cover]

theorem earlier_lt {k d e : ℕ} (h : 0 < d) (lt : d < e) (hf : factor k d = factor k e) :
    (earlier k d).card < (earlier k e).card := by
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨hu, eq⟩ := mem_filter.mp hu
    obtain ⟨h1, h2⟩ := mem_Ico.mp hu
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, h2.trans lt⟩, eq.trans hf⟩
  · intro inc
    have hm : d ∈ earlier k e := mem_filter.mpr ⟨mem_Ico.mpr ⟨h, lt⟩, hf⟩
    exact (Nat.lt_irrefl d) (mem_Ico.mp (mem_filter.mp (inc hm)).1).2

theorem earlier_injective {k d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hf : factor k d = factor k e) (hr : (earlier k d).card = (earlier k e).card) :
    d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact False.elim ((earlier_lt hd h hf).ne hr)
  · exact h
  · exact False.elim ((earlier_lt he h hf.symm).ne hr.symm)

theorem earlier_image (k d : ℕ) :
    (earlier k d).image (fun u => (earlier k u).card) = range (earlier k d).card := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨hu, hf⟩ := mem_filter.mp hu
    obtain ⟨hp, hl⟩ := mem_Ico.mp hu
    exact mem_range.mpr (earlier_lt hp hl hf)
  · rw [card_range]
    refine le_of_eq (card_image_of_injOn ?_).symm
    intro u hu v hv he
    obtain ⟨hu, fu⟩ := mem_filter.mp hu
    obtain ⟨hv, fv⟩ := mem_filter.mp hv
    exact earlier_injective (mem_Ico.mp hu).1 (mem_Ico.mp hv).1 (fu.trans fv.symm) he

private theorem tag_eq_iff {k d : ℕ} {i : Piece} :
    tag k d = i ↔ factor k d = i.1 ∧ (earlier k d).card / (64 * threshold k) = i.2 := by
  cases i
  exact Prod.mk.injEq .. |>.to_iff

theorem block_size {k : ℕ} {D : Mask} {i : Piece} (hD : ∀ d ∈ D, 0 < d) :
    (block k D i).card ≤ 64 * threshold k := by
  have hn := batch_pos k
  generalize heq : 64 * threshold k = n at hn ⊢
  rw [← card_range n]
  refine card_le_card_of_injOn (fun d => (earlier k d).card % n) ?_ ?_
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hn)
  intro d hd e he eq
  obtain ⟨hd, td⟩ := mem_filter.mp hd
  obtain ⟨he, te⟩ := mem_filter.mp he
  obtain ⟨hf,hr⟩ := tag_eq_iff.mp (td.trans te.symm)
  change (earlier k d).card / (64 * threshold k) = (earlier k e).card / (64 * threshold k) at hr
  rw [heq] at hr
  refine earlier_injective (hD d hd) (hD e he) hf ?_
  change (earlier k d).card % n = (earlier k e).card % n at eq
  have g := Nat.mod_add_div (earlier k d).card n
  rw [eq, hr, Nat.mod_add_div] at g
  exact g.symm

theorem block_card_le {k x : ℕ} {D : Mask} {i : Piece} (hD : D ⊆ Icc 1 x) :
    (block k D i).card ≤ 64 * threshold k :=
  block_size (fun _ hd => (mem_Icc.mp (hD hd)).1)

/-- In the global interval, any block before another block of its divisor is full. -/
theorem full_before {k x : ℕ} {i j : Piece}
    (hj : j ∈ pieces k (Icc 1 x)) (h : i.1 = j.1) (lt : i.2 < j.2) :
    (block k (Icc 1 x) i).card = 64 * threshold k := by
  refine le_antisymm (block_card_le (Subset.refl _)) ?_
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hj
  have hn := batch_pos k
  change i.2 < (earlier k d).card / (64 * threshold k) at lt
  change i.1 = factor k d at h
  generalize heq : 64 * threshold k = n at hn lt ⊢
  have bound : (i.2+1)*n ≤ (earlier k d).card :=
    (Nat.le_div_iff_mul_le hn).mp lt
  have sub : range n ⊆ (block k (Icc 1 x) i).image
      (fun e => (earlier k e).card % n) := by
    intro r hr
    have hr' := mem_range.mp hr
    have hm : r + n*i.2 ∈ range (earlier k d).card := by
      rw [add_mul, one_mul, mul_comm i.2] at bound
      exact mem_range.mpr (by omega)
    rw [← earlier_image] at hm
    obtain ⟨e, he, ee⟩ := mem_image.mp hm
    obtain ⟨he, ef⟩ := mem_filter.mp he
    obtain ⟨ep, el⟩ := mem_Ico.mp he
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨ep, el.le.trans (mem_Icc.mp hd).2⟩, ?_⟩, ?_⟩
    · refine tag_eq_iff.mpr ⟨ef.trans h.symm, ?_⟩
      rw [heq, ee, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr', zero_add]
    · rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
  exact (card_range n).symm.le.trans ((card_le_card sub).trans card_image_le)

end Erdos1189.Fixed
