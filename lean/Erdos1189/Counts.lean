import Erdos1189.Criterion
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exact cutoff counts and both extremes

All the functions in the first block are finite arithmetic operations.
The witness definitions on infinite domains enter only in the theorems.
-/

open Finset
namespace Erdos1189

instance (N : ℕ) (M : Finset ℕ) : Decidable (test N M) := by
  unfold test
  infer_instance

def bound (k : ℕ) := 2 ^ (k - 1)

def catalogue (k x : ℕ) :=
  ((Icc 2 x).powersetCard k).filter (fun M => cost (period M) < k ∧ test (period M) M)

def countTo (k x : ℕ) := (catalogue k x).card

def count (k : ℕ) := countTo k (bound k)

def extrema (k : ℕ) : ℕ × ℕ :=
  (((range (bound k)).filter (fun x => countTo k x = 0)).card,
   ((range (bound k)).filter (fun x => countTo k x < count k)).card)

noncomputable section
open scoped Classical

noncomputable def irreducibleCount (k : ℕ) : ℕ :=
  {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k}.ncard

def largestModulus (k : ℕ) : Set ℕ :=
  {n | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧ IsGreatest (M : Set ℕ) n}

variable {k x n : ℕ} {M : Finset ℕ}

theorem mem_catalogue : M ∈ catalogue k x ↔
    IsIrreducibleCoveringSet M ∧ M.card = k ∧ ∀ m ∈ M, m ≤ x := by
  rw [catalogue, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, -, ht⟩
    have h : ∀ m ∈ M, 1 < m := fun m hm => (mem_Icc.mp (hs hm)).1
    exact ⟨(test_iff (Nat.pos_of_ne_zero (period_ne h)) h
      (fun _ hm => divides_period hm)).mp ht, hc, fun _ hm => (mem_Icc.mp (hs hm)).2⟩
  · rintro ⟨hi, hc, hx⟩
    have h := hi.1.1
    exact ⟨⟨fun m hm => mem_Icc.mpr ⟨h m hm, hx m hm⟩, hc⟩, (simpson hi).trans_eq hc,
      (test_iff (Nat.pos_of_ne_zero (period_ne h)) h
      (fun _ hm => divides_period hm)).mpr hi⟩

theorem mem_full : M ∈ catalogue k (bound k) ↔ IsIrreducibleCoveringSet M ∧ M.card = k := by
  rw [mem_catalogue]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hi, hc⟩ =>
    ⟨hi, hc, fun m hm => by rw [← hc]; exact modulus_bound hi m hm⟩⟩

theorem exact_count (k : ℕ) : irreducibleCount k = count k := by
  have he : {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k} =
      ↑(catalogue k (bound k)) := Set.ext fun _ => mem_full.symm
  unfold irreducibleCount count countTo
  rw [he, Set.ncard_coe_finset]

/-- A common period permits product expansions over the whole interval. -/
theorem catalogue_common (k x N : ℕ) (hn : 0 < N) (hd : ∀ m ∈ Icc 2 x, m ∣ N) :
    catalogue k x = ((Icc 2 x).powersetCard k).filter (test N) := by
  ext M
  rw [mem_catalogue, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨hi, hc, hx⟩
    have hs : M ⊆ Icc 2 x := fun m hm => mem_Icc.mpr ⟨hi.1.1 m hm, hx m hm⟩
    exact ⟨⟨hs, hc⟩, (test_iff hn hi.1.1 (fun _ hm => hd _ (hs hm))).mpr hi⟩
  · rintro ⟨⟨hs, hc⟩, ht⟩
    have h : ∀ m ∈ M, 1 < m := fun _ hm => (mem_Icc.mp (hs hm)).1
    exact ⟨(test_iff hn h (fun _ hm => hd _ (hs hm))).mp ht, hc,
      fun _ hm => (mem_Icc.mp (hs hm)).2⟩

theorem catalogue_factorial (k x : ℕ) :
    catalogue k x = ((Icc 2 x).powersetCard k).filter (test x.factorial) :=
  catalogue_common _ _ _ (Nat.factorial_pos x) fun _ hm =>
    Nat.dvd_factorial (Nat.zero_lt_one.trans (mem_Icc.mp hm).1) (mem_Icc.mp hm).2

theorem largest_set (k : ℕ) :
    largestModulus k = ↑((catalogue k (bound k)).image (fun M => M.sup id)) := by
  ext n
  rw [mem_coe, mem_image]
  constructor
  · rintro ⟨M, hi, hc, hn⟩
    refine ⟨M, mem_full.mpr ⟨hi, hc⟩, le_antisymm ?_ (le_sup (f := id) hn.1)⟩
    exact Finset.sup_le_iff.mpr fun _ hm => hn.2 hm
  · rintro ⟨M, hm, rfl⟩
    obtain ⟨hi, hc⟩ := mem_full.mp hm
    obtain ⟨t, ht, he⟩ := exists_mem_eq_sup M hi.1.nonempty id
    exact ⟨M, hi, hc, he ▸ ht, fun _ hz => le_sup (f := id) hz⟩

theorem largest_le (hn : n ∈ largestModulus k) : n ≤ bound k := by
  obtain ⟨M, hi, rfl, hm⟩ := hn
  exact modulus_bound hi n hm.1

theorem countTo_pos :
    0 < countTo k x ↔ ∃ n ∈ largestModulus k, n ≤ x := by
  rw [countTo, card_pos]
  constructor
  · rintro ⟨M, h⟩
    obtain ⟨hi, hc, hx⟩ := mem_catalogue.mp h
    have hn := isGreatest_max' M hi.1.nonempty
    exact ⟨_, ⟨M, hi, hc, hn⟩, hx _ hn.1⟩
  · rintro ⟨n, ⟨M, hi, hc, hn⟩, hx⟩
    exact ⟨M, mem_catalogue.mpr ⟨hi, hc, fun _ hm => (hn.2 hm).trans hx⟩⟩

theorem countTo_lt :
    countTo k x < count k ↔ ∃ n ∈ largestModulus k, x < n := by
  have hs : catalogue k x ⊆ catalogue k (bound k) := by
    intro M hm
    obtain ⟨hi, hc, _⟩ := mem_catalogue.mp hm
    exact mem_full.mpr ⟨hi, hc⟩
  constructor
  · intro h
    obtain ⟨M, hm, hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (catalogue k x).card < (catalogue k (bound k)).card from h)
    obtain ⟨hi, hc⟩ := mem_full.mp hm
    have hmax := isGreatest_max' M hi.1.nonempty
    refine ⟨_, ⟨M, hi, hc, hmax⟩, lt_of_not_ge ?_⟩
    intro he
    exact hn (mem_catalogue.mpr ⟨hi, hc, fun _ hf => (hmax.2 hf).trans he⟩)
  · rintro ⟨n, ⟨M, hi, hc, hn⟩, hx⟩
    exact card_lt_card ((ssubset_iff_of_subset hs).mpr
      ⟨M, mem_full.mpr ⟨hi, hc⟩, fun h => hx.not_ge ((mem_catalogue.mp h).2.2 n hn.1)⟩)

theorem exact_extrema (k : ℕ) (hk : ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k) :
    IsLeast (largestModulus k) (extrema k).1 ∧
    IsGreatest (largestModulus k) (extrema k).2 := by
  let L := (catalogue k (bound k)).image (fun M => M.sup id)
  have he : largestModulus k = (L : Set ℕ) := largest_set k
  obtain ⟨M, hm⟩ := hk
  have hn : L.Nonempty := image_nonempty.mpr ⟨M, mem_full.mpr hm⟩
  have hlo : IsLeast (largestModulus k) (L.min' hn) := he.symm ▸ isLeast_min' L hn
  have hhi : IsGreatest (largestModulus k) (L.max' hn) := he.symm ▸ isGreatest_max' L hn
  have hl : (range (bound k)).filter (fun x => countTo k x = 0) = range (L.min' hn) := by
    ext x
    rw [mem_filter, mem_range, mem_range]
    constructor
    · rintro ⟨-, h⟩
      exact lt_of_not_ge fun hx =>
        (countTo_pos.mpr ⟨_, hlo.1, hx⟩).ne' h
    · intro hx
      refine ⟨hx.trans_le (largest_le hlo.1), Nat.eq_zero_of_not_pos fun h => ?_⟩
      obtain ⟨n, hn', hnx⟩ := countTo_pos.mp h
      exact hx.not_ge ((hlo.2 hn').trans hnx)
  have hu : (range (bound k)).filter (fun x => countTo k x < count k) = range (L.max' hn) := by
    ext x
    rw [mem_filter, mem_range, mem_range, countTo_lt]
    constructor
    · rintro ⟨-, n, hn', hnx⟩
      exact hnx.trans_le (hhi.2 hn')
    · intro hx
      exact ⟨hx.trans_le (largest_le hhi.1), _, hhi.1, hx⟩
  unfold extrema
  rw [hl, hu, card_range, card_range]
  exact ⟨hlo, hhi⟩

end
end Erdos1189
