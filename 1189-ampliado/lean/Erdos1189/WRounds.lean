/-
SPDX-License-Identifier: Apache-2.0
Adapted 24 December 2026 for Lean 4.34.1, with narrower imports, file
boundaries and changes to proofs. Source lines 3522--4822 of
Raditya Muhyidin Wijaya, Counting irreducible covering sets by prime extensions,
v1.0, 20 December 2026, https://doi.org/10.5281/zenodo.25438616.
The upper bound is credited in that deposit to @gdyan2022, the PNT component
to PrimeNumberTheoremAnd and @ldy985. The lower bound credits Star Fleet Math
and Wouter van Doorn for the frame. See the accompanying notices.
-/
import Erdos1189.WBoxes
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Bound

/- Section 3: Single-Path Codimension-1 Extraction (Lemma B) and Iterated Round Decomposition. -/

namespace Erdos1189BBMST

open Finset Real Filter
open scoped Classical

section ExtractionAndRounds

/-- Cardinality of a product box `{ x | (∀ u ∉ I, x u = z u) ∧ (∀ u ∈ I, x u ∈ A u) }`. -/
lemma card_box_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (I : Finset ι) (z : (i : ι) → S i) (A : (i : ι) → Finset (S i)) :
    (Finset.univ.filter fun x : (i : ι) → S i =>
      (∀ u ∉ I, x u = z u) ∧ (∀ u ∈ I, x u ∈ A u)).card =
      ∏ u ∈ I, (A u).card := by
  let F : (i : ι) → Finset (S i) := fun u => if u ∈ I then A u else {z u}
  have heq : (Finset.univ.filter fun x : (i : ι) → S i =>
      (∀ u ∉ I, x u = z u) ∧ (∀ u ∈ I, x u ∈ A u)) = Fintype.piFinset F := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, F]
    constructor
    · rintro ⟨hout, hin⟩ u
      split_ifs with hu
      · exact hin u hu
      · exact Finset.mem_singleton.mpr (hout u hu)
    · intro h
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have := h u; simp [hu] at this; exact this
      · have := h u; simp [hu] at this; exact this
  rw [heq, Fintype.card_piFinset]
  have hprod : ∏ u : ι, (F u).card =
      (∏ u ∈ I, (F u).card) * (∏ u ∈ Finset.univ \ I, (F u).card) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
  rw [hprod]
  have h1 : ∏ u ∈ I, (F u).card = ∏ u ∈ I, (A u).card :=
    Finset.prod_congr rfl fun u hu => by simp [F, hu]
  have h2 : ∏ u ∈ Finset.univ \ I, (F u).card = 1 :=
    Finset.prod_eq_one fun u hu => by
      have hnot : u ∉ I := (Finset.mem_sdiff.mp hu).2
      simp [F, hnot]
  rw [h1, h2, mul_one]

/-- Cardinality of the intersection of a hyperplane `H` with a box `B`, bounded by `B.card / (C - 1)^2`
whenever `H` fixes at least 2 coordinates in `I` and every `u ∈ I` has `|A u| ≥ c`. -/
lemma card_hplane_inter_box_mul_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (I : Finset ι) (z : (i : ι) → S i) (A : (i : ι) → Finset (S i))
    {c : ℕ} (hc : ∀ u ∈ I, c ≤ (A u).card)
    {H : HPlane ι S} (h2 : 2 ≤ (H.fixed ∩ I).card) :
    let B := Finset.univ.filter fun x : (i : ι) → S i =>
      (∀ u ∉ I, x u = z u) ∧ (∀ u ∈ I, x u ∈ A u)
    (B.filter H.mem).card * c ^ 2 ≤ B.card := by
  intro B
  by_cases hne : (B.filter H.mem).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    rcases Finset.mem_filter.mp hx₀ with ⟨hx₀B, hx₀H⟩
    rcases Finset.mem_filter.mp hx₀B with ⟨_, hx₀out, hx₀in⟩
    let F_I := H.fixed ∩ I
    let A' : (i : ι) → Finset (S i) := fun u =>
      match H u with
      | some a => {a}
      | none => A u
    have hsub : B.filter H.mem ⊆ Finset.univ.filter fun x : (i : ι) → S i =>
        (∀ u ∉ I, x u = z u) ∧ (∀ u ∈ I, x u ∈ A' u) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hxH⟩
      rcases Finset.mem_filter.mp hxB with ⟨_, hxout, hxin⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxout, fun u hu => ?_⟩
      dsimp only [A']
      cases hHu : H u with
      | none => exact hxin u hu
      | some a => exact Finset.mem_singleton.mpr (hxH u a hHu)
    have hcard_le : (B.filter H.mem).card ≤ ∏ u ∈ I, (A' u).card :=
      (Finset.card_le_card hsub).trans (card_box_eq_prod I z A').le
    have hprod_A' : ∏ u ∈ I, (A' u).card = ∏ u ∈ I \ F_I, (A u).card := by
      have hsplit : I = (I \ F_I) ∪ F_I := (Finset.sdiff_union_of_subset Finset.inter_subset_right).symm
      conv_lhs => rw [hsplit, Finset.prod_union Finset.sdiff_disjoint]
      have h1 : ∏ u ∈ I \ F_I, (A' u).card = ∏ u ∈ I \ F_I, (A u).card := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
        have hunotF : u ∉ H.fixed := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mpr ⟨h, huI⟩)
        have hnone : H u = none := notMem_fixed_iff.mp hunotF
        simp [A', hnone]
      have h2' : ∏ u ∈ F_I, (A' u).card = 1 := by
        refine Finset.prod_eq_one fun u hu => ?_
        have hsome : (H u).isSome := mem_fixed_iff.mp (Finset.mem_inter.mp hu).1
        rcases Option.isSome_iff_exists.mp hsome with ⟨a, ha⟩
        simp [A', ha]
      rw [h1, h2', mul_one]
    have hB_eq : B.card = (∏ u ∈ I \ F_I, (A u).card) * (∏ u ∈ F_I, (A u).card) := by
      have hsplit : I = (I \ F_I) ∪ F_I := (Finset.sdiff_union_of_subset Finset.inter_subset_right).symm
      rw [card_box_eq_prod]
      conv_lhs => rw [hsplit, Finset.prod_union Finset.sdiff_disjoint]
    have hFI2 : 2 ≤ F_I.card := h2
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < F_I.card)
    have hpair : {u₁, u₂} ⊆ F_I := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | h
      · exact hu₁
      · rw [Finset.mem_singleton.mp h]; exact hu₂
    have hprod_ge : c ^ 2 ≤ ∏ u ∈ F_I, (A u).card := by
      have h1 : ∏ u ∈ ({u₁, u₂} : Finset ι), (A u).card ≤ ∏ u ∈ F_I, (A u).card := by
        rw [← Finset.prod_sdiff hpair]
        have hpos : 1 ≤ ∏ u ∈ F_I \ {u₁, u₂}, (A u).card := by
          refine Finset.one_le_prod fun u hu => ?_
          have huI : u ∈ I := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
          exact Finset.card_pos.mpr ⟨x₀ u, hx₀in u huI⟩
        calc ∏ u ∈ ({u₁, u₂} : Finset ι), (A u).card
            = 1 * ∏ u ∈ ({u₁, u₂} : Finset ι), (A u).card := (one_mul _).symm
          _ ≤ (∏ u ∈ F_I \ {u₁, u₂}, (A u).card) * ∏ u ∈ ({u₁, u₂} : Finset ι), (A u).card :=
            Nat.mul_le_mul_right _ hpos
      rw [Finset.prod_pair hne12] at h1
      have hc1 : c ≤ (A u₁).card := hc u₁ (Finset.mem_inter.mp hu₁).2
      have hc2 : c ≤ (A u₂).card := hc u₂ (Finset.mem_inter.mp hu₂).2
      calc c ^ 2 = c * c := sq c
        _ ≤ (A u₁).card * (A u₂).card := Nat.mul_le_mul hc1 hc2
        _ ≤ ∏ u ∈ F_I, (A u).card := h1
    rw [hB_eq]
    calc (B.filter H.mem).card * c ^ 2
        ≤ (∏ u ∈ I \ F_I, (A u).card) * c ^ 2 := by rw [← hprod_A']; exact Nat.mul_le_mul_right _ hcard_le
      _ ≤ (∏ u ∈ I \ F_I, (A u).card) * (∏ u ∈ F_I, (A u).card) := Nat.mul_le_mul_left _ hprod_ge
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- **Lemma B (Single-Path Codimension-1 Extraction)**:
Given a minimal hyperplane cover `A` of size `k`, a subset of big coordinates `V_big` with
`|S v| ≥ C` and `k < (C - 1)^2` (`2 ≤ C`), and any `H_star ∈ A` with private point `z`,
there exists a nodup sequence `seq` of big coordinates and pairwise disjoint codimension-1 buckets
`buckets v ⊆ A.erase H_star` such that:
1. `H_star.fixed ∩ V_big ⊆ seq.toFinset`,
2. for every `v ∈ seq`, `|S v| ≤ (buckets v).card + C`,
3. for every `i < seq.length` and `H ∈ buckets (seq[i])`:
   - `H.fixed ∩ V_big ⊆ insert (seq[i]) (seq.take i).toFinset`,
   - `(H (seq[i])).isSome` and `H ↦ H (seq[i])` is injective on `buckets (seq[i])`,
   - for all `u ∈ V_big`, `u ≠ seq[i] → H u = none ∨ H u = some (z u)`. -/
theorem single_path_extract {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {A : Finset (HPlane ι S)} (hA : IsMinCover A)
    (V_big : Finset ι) {C : ℕ} (hC2 : 2 ≤ C) (hCsq : A.card < (C - 1) ^ 2)
    {H_star : HPlane ι S} (_hHsA : H_star ∈ A)
    (z : (i : ι) → S i) (hzH : H_star.mem z)
    (hzpriv : ∀ H ∈ A, H ≠ H_star → ¬ H.mem z) :
    ∃ (seq : List ι) (buckets : ι → Finset (HPlane ι S)),
      seq.Nodup ∧
      (∀ v ∈ seq, v ∈ V_big) ∧
      H_star.fixed ∩ V_big ⊆ seq.toFinset ∧
      (∀ v ∈ seq, buckets v ⊆ A.erase H_star) ∧
      (∀ v ∈ seq, Fintype.card (S v) ≤ (buckets v).card + C) ∧
      (∀ i j : Fin seq.length, i ≠ j → Disjoint (buckets (seq.get i)) (buckets (seq.get j))) ∧
      (∀ i : Fin seq.length, ∀ H ∈ buckets (seq.get i),
        H.fixed ∩ V_big ⊆ insert (seq.get i) (seq.take i.val).toFinset ∧
        (H (seq.get i)).isSome ∧
        (∀ u ∈ V_big, u ≠ seq.get i → H u = none ∨ H u = some (z u))) ∧
      (∀ v ∈ seq, Set.InjOn (fun H : HPlane ι S => H v) (buckets v)) := by
  -- Outer induction on `I.card`, maintaining `(W, I = V_big \ W, rem, buck, buck_done)`
  suffices hmain : ∀ (m : ℕ) (W : Finset ι)
      (rem : (v : ι) → Finset (S v))
      (buck : ι → Finset (HPlane ι S)),
      W ⊆ V_big →
      (V_big \ W).card ≤ m →
      (∀ v ∈ V_big \ W, z v ∈ rem v) →
      (∀ v ∈ V_big \ W, buck v ⊆ A.erase H_star) →
      (∀ v ∈ V_big \ W, (buck v).card + (rem v).card = Fintype.card (S v)) →
      (∀ v ∈ V_big \ W, ∀ H ∈ buck v,
        (∃ a, H v = some a ∧ a ∉ rem v) ∧
        H.fixed ∩ V_big ⊆ insert v W ∧
        (∀ u ∈ V_big, u ≠ v → H u = none ∨ H u = some (z u))) →
      (∀ v ∈ V_big \ W, Set.InjOn (fun H : HPlane ι S => H v) (buck v)) →
      (∀ v ∈ V_big \ W, ∀ w ∈ V_big \ W, v ≠ w → Disjoint (buck v) (buck w)) →
      ∃ (seq : List ι) (buckets : ι → Finset (HPlane ι S)),
        seq.Nodup ∧
        (∀ v ∈ seq, v ∈ V_big \ W) ∧
        H_star.fixed ∩ (V_big \ W) ⊆ seq.toFinset ∧
        (∀ v ∈ seq, buckets v ⊆ A.erase H_star) ∧
        (∀ v ∈ seq, Fintype.card (S v) ≤ (buckets v).card + C) ∧
        (∀ i j : Fin seq.length, i ≠ j → Disjoint (buckets (seq.get i)) (buckets (seq.get j))) ∧
        (∀ i : Fin seq.length, ∀ H ∈ buckets (seq.get i),
          H.fixed ∩ V_big ⊆ insert (seq.get i) (W ∪ (seq.take i.val).toFinset) ∧
          (∃ a, H (seq.get i) = some a ∧ a ≠ z (seq.get i)) ∧
          (∀ u ∈ V_big, u ≠ seq.get i → H u = none ∨ H u = some (z u))) ∧
        (∀ v ∈ seq, Set.InjOn (fun H : HPlane ι S => H v) (buckets v)) by
    obtain ⟨seq, buckets, hnod, hsub, hcov, hbuckA, hcard, hdisj, hprop, hinj⟩ :=
      hmain V_big.card ∅ (fun _ => Finset.univ) (fun _ => ∅)
        (Finset.empty_subset _) (by simp)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.empty_subset _)
        (fun _ _ => by simp) (fun _ _ _ h => absurd h (Finset.notMem_empty _))
        (fun _ _ _ h => absurd h (Finset.notMem_empty _))
        (fun _ _ _ _ _ => Finset.disjoint_empty_left _)
    refine ⟨seq, buckets, hnod,
      fun v hv => (Finset.mem_sdiff.mp (hsub v hv)).1,
      by simpa using hcov, hbuckA, hcard, hdisj, ?_, hinj⟩
    intro i H hH
    rcases hprop i H hH with ⟨hfix, ⟨a, ha, _⟩, hout⟩
    rw [Finset.empty_union] at hfix
    exact ⟨hfix, by rw [ha]; rfl, hout⟩
  intro m
  induction m with
  | zero =>
    intro W rem buck hWV hI0 _ _ _ _ _ _
    have hIe : V_big \ W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hI0)
    refine ⟨[], fun _ => ∅, List.nodup_nil, by simp, by simp [hIe],
      by simp, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  | succ m ihm =>
    intro W rem buck hWV hIm hzrem hbuckA hsumcard hbuckP hinjB hdisjB
    set I := V_big \ W
    -- Inner induction on `∑ v ∈ I, (rem v).card` to exhaust all codimension-1 hyperplanes on `I`
    suffices hinner : ∀ (r : ℕ) (rem' : (v : ι) → Finset (S v)) (buck' : ι → Finset (HPlane ι S)),
        (∑ v ∈ I, (rem' v).card) ≤ r →
        (∀ v ∈ I, z v ∈ rem' v) →
        (∀ v ∈ I, buck' v ⊆ A.erase H_star) →
        (∀ v ∈ I, (buck' v).card + (rem' v).card = Fintype.card (S v)) →
        (∀ v ∈ I, ∀ H ∈ buck' v,
          (∃ a, H v = some a ∧ a ∉ rem' v) ∧
          H.fixed ∩ V_big ⊆ insert v W ∧
          (∀ u ∈ V_big, u ≠ v → H u = none ∨ H u = some (z u))) →
        (∀ v ∈ I, Set.InjOn (fun H : HPlane ι S => H v) (buck' v)) →
        (∀ v ∈ I, ∀ w ∈ I, v ≠ w → Disjoint (buck' v) (buck' w)) →
        ∃ (seq : List ι) (buckets : ι → Finset (HPlane ι S)),
          seq.Nodup ∧
          (∀ v ∈ seq, v ∈ I) ∧
          H_star.fixed ∩ I ⊆ seq.toFinset ∧
          (∀ v ∈ seq, buckets v ⊆ A.erase H_star) ∧
          (∀ v ∈ seq, Fintype.card (S v) ≤ (buckets v).card + C) ∧
          (∀ i j : Fin seq.length, i ≠ j → Disjoint (buckets (seq.get i)) (buckets (seq.get j))) ∧
          (∀ i : Fin seq.length, ∀ H ∈ buckets (seq.get i),
            H.fixed ∩ V_big ⊆ insert (seq.get i) (W ∪ (seq.take i.val).toFinset) ∧
            (∃ a, H (seq.get i) = some a ∧ a ≠ z (seq.get i)) ∧
            (∀ u ∈ V_big, u ≠ seq.get i → H u = none ∨ H u = some (z u))) ∧
          (∀ v ∈ seq, Set.InjOn (fun H : HPlane ι S => H v) (buckets v)) by
      exact hinner (∑ v ∈ I, (rem v).card) rem buck le_rfl hzrem hbuckA hsumcard hbuckP hinjB hdisjB
    intro r
    induction r with
    | zero =>
      intro rem' buck' hr0 hz' hbuckA' hsum' hbuckP' hinj' hdisj'
      have hIe : I = ∅ := by
        by_contra hne
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 1 ≤ (rem' v).card := Finset.card_pos.mpr ⟨z v, hz' v hv⟩
        have hle := Finset.single_le_sum (f := fun u => (rem' u).card) (fun _ _ => Nat.zero_le _) hv
        omega
      refine ⟨[], fun _ => ∅, List.nodup_nil, by simp, by simp [hIe],
        by simp, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    | succ r ihr =>
      intro rem' buck' hr hz' hbuckA' hsum' hbuckP' hinj' hdisj'
      -- Check if there is a codimension-1 hyperplane `H ∈ A.erase H_star` intersecting the box
      by_cases hex : ∃ v ∈ I, ∃ a ∈ (rem' v).erase (z v), ∃ H ∈ A.erase H_star,
          (∀ u ∉ I, H u = none ∨ H u = some (z u)) ∧
          H.fixed ∩ I = {v} ∧ H v = some a
      · obtain ⟨v₀, hv₀I, a₀, ha₀mem, H₀, hH₀A, hH₀out, hH₀fix, hH₀v⟩ := hex
        rcases Finset.mem_erase.mp ha₀mem with ⟨ha₀ne, ha₀rem⟩
        let rem'' : (v : ι) → Finset (S v) := fun v =>
          if h : v₀ = v then h ▸ (rem' v₀).erase a₀ else rem' v
        let buck'' : ι → Finset (HPlane ι S) := fun v => if v = v₀ then insert H₀ (buck' v) else buck' v
        -- Show `H₀ ∉ buck' w` for all `w ∈ I`
        have hH₀not : ∀ w ∈ I, H₀ ∉ buck' w := by
          intro w hw hmem
          obtain ⟨⟨b, hH₀w, hbnot⟩, _, _⟩ := hbuckP' w hw H₀ hmem
          have hwfix : w ∈ H₀.fixed ∩ I := Finset.mem_inter.mpr ⟨mem_fixed_iff.mpr (by simp [hH₀w]), hw⟩
          rw [hH₀fix, Finset.mem_singleton] at hwfix
          subst hwfix
          rw [hH₀v] at hH₀w
          exact hbnot ((Option.some.inj hH₀w) ▸ ha₀rem)
        have hsum_dec : ∑ v ∈ I, (rem'' v).card ≤ r := by
          have h1 : (rem'' v₀).card + 1 = (rem' v₀).card := by
            simp only [rem'', ↓reduceDIte]
            exact Finset.card_erase_add_one ha₀rem
          have h2 : ∑ v ∈ I, (rem'' v).card + 1 = ∑ v ∈ I, (rem' v).card := by
            rw [← Finset.add_sum_erase I (fun v => (rem'' v).card) hv₀I,
                ← Finset.add_sum_erase I (fun v => (rem' v).card) hv₀I]
            have hrest : ∑ v ∈ I.erase v₀, (rem'' v).card = ∑ v ∈ I.erase v₀, (rem' v).card :=
              Finset.sum_congr rfl fun v hv => by
                have hne : v₀ ≠ v := (Finset.mem_erase.mp hv).1.symm
                simp [rem'', hne]
            rw [hrest]; omega
          omega
        refine ihr rem'' buck'' hsum_dec ?_ ?_ ?_ ?_ ?_ ?_
        · intro v hv
          dsimp only [rem'']
          split_ifs with hvv
          · subst hvv; exact Finset.mem_erase.mpr ⟨ha₀ne.symm, hz' v₀ hv⟩
          · exact hz' v hv
        · intro v hv
          dsimp only [buck'']
          split_ifs with hvv
          · exact Finset.insert_subset hH₀A (hbuckA' v hv)
          · exact hbuckA' v hv
        · intro v hv
          dsimp only [rem'', buck'']
          by_cases hvv : v₀ = v
          · subst hvv
            simp only [↓reduceDIte, ↓reduceIte]
            rw [Finset.card_insert_of_notMem (hH₀not v₀ hv)]
            have her := Finset.card_erase_add_one ha₀rem
            have h0 := hsum' v₀ hv
            omega
          · have hvv' : v ≠ v₀ := fun h => hvv h.symm
            simp only [dite_eq_right hvv, ite_eq_right hvv']
            exact hsum' v hv
        · intro v hv H hH
          dsimp only [buck''] at hH
          by_cases hvv : v₀ = v
          · subst hvv
            simp only [↓reduceIte] at hH
            rcases Finset.mem_insert.mp hH with rfl | hHold
            · refine ⟨⟨a₀, hH₀v, ?_⟩, ?_, ?_⟩
              · simp [rem'']
              · intro u hu
                rcases Finset.mem_inter.mp hu with ⟨huF, huV⟩
                by_cases huW : u ∈ W
                · exact Finset.mem_insert_of_mem huW
                · have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨huV, huW⟩
                  have hu1 : u ∈ H.fixed ∩ I := Finset.mem_inter.mpr ⟨huF, huI⟩
                  rw [hH₀fix, Finset.mem_singleton] at hu1
                  exact Finset.mem_insert.mpr (Or.inl hu1)
              · intro u huV huv
                by_cases huI : u ∈ I
                · left
                  apply notMem_fixed_iff.mp
                  intro huF
                  have : u ∈ H.fixed ∩ I := Finset.mem_inter.mpr ⟨huF, huI⟩
                  rw [hH₀fix, Finset.mem_singleton] at this
                  exact huv this
                · exact hH₀out u huI
            · rcases hbuckP' v₀ hv H hHold with ⟨⟨b, hHb, hbnot⟩, hfix, hout⟩
              exact ⟨⟨b, hHb, by simp [rem'', Finset.mem_erase, hbnot]⟩, hfix, hout⟩
          · have hvv' : v ≠ v₀ := fun h => hvv h.symm
            simp only [ite_eq_right hvv'] at hH
            rcases hbuckP' v hv H hH with ⟨⟨b, hHb, hbnot⟩, hfix, hout⟩
            exact ⟨⟨b, hHb, by simp [rem'', hvv, hbnot]⟩, hfix, hout⟩
        · intro v hv
          dsimp only [buck'']
          split_ifs with hvv
          · subst hvv
            intro H₁ hH₁ H₂ hH₂ heq
            dsimp only at heq
            rcases Finset.mem_insert.mp hH₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp hH₂ with rfl | h2
            · rfl
            · rcases hbuckP' v hv H₂ h2 with ⟨⟨b, hH₂v, hbnot⟩, _, _⟩
              rw [hH₀v, hH₂v] at heq
              exact absurd ((Option.some.inj heq) ▸ ha₀rem) hbnot
            · rcases hbuckP' v hv H₁ h1 with ⟨⟨b, hH₁v, hbnot⟩, _, _⟩
              rw [hH₁v, hH₀v] at heq
              exact absurd ((Option.some.inj heq.symm) ▸ ha₀rem) hbnot
            · exact hinj' v hv h1 h2 heq
          · exact hinj' v hv
        · intro v hv w hw hvw
          dsimp only [buck'']
          by_cases h1 : v = v₀ <;> by_cases h2 : w = v₀
          · exact absurd (h1.trans h2.symm) hvw
          · subst h1
            simp only [↓reduceIte, ite_eq_right h2]
            rw [Finset.disjoint_insert_left]
            exact ⟨hH₀not w hw, hdisj' v hv w hw hvw⟩
          · subst h2
            simp only [ite_eq_right h1, ↓reduceIte]
            rw [Finset.disjoint_insert_right]
            exact ⟨hH₀not v hv, hdisj' v hv w hw hvw⟩
          · simp only [ite_eq_right h1, ite_eq_right h2]
            exact hdisj' v hv w hw hvw
      · -- Inner shrinking stopped! Either `H_star.fixed ∩ I = ∅` (done) or some `v* ∈ I` has `(rem' v*).card ≤ C`.
        by_cases hdone : H_star.fixed ∩ I = ∅
        · refine ⟨[], fun _ => ∅, List.nodup_nil, by simp, by simp [hdone],
            by simp, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
        · -- Show `∃ v* ∈ I, (rem' v*).card ≤ C`
          have hex_small : ∃ v ∈ I, (rem' v).card ≤ C := by
            by_contra hall
            push Not at hall
            -- Every `v ∈ I` has `C < (rem' v).card`, so `C - 1 ≤ ((rem' v).erase (z v)).card`.
            let A_minus : (v : ι) → Finset (S v) := fun v => (rem' v).erase (z v)
            have hAm_ge : ∀ v ∈ I, C - 1 ≤ (A_minus v).card := by
              intro v hv
              have h1 := hall v hv
              have h2 := Finset.card_erase_add_one (hz' v hv)
              dsimp only [A_minus]; omega
            let B_minus := Finset.univ.filter fun x : (i : ι) → S i =>
              (∀ u ∉ I, x u = z u) ∧ (∀ u ∈ I, x u ∈ A_minus u)
            have hBm_pos : 0 < B_minus.card := by
              rw [card_box_eq_prod]
              refine Finset.prod_pos fun v hv => ?_
              have := hAm_ge v hv; omega
            -- `H_star` is disjoint from `B_minus` because `H_star.fixed ∩ I ≠ ∅`
            obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
            rcases Finset.mem_inter.mp hu₀ with ⟨hu₀F, hu₀I⟩
            obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp (mem_fixed_iff.mp hu₀F)
            have hb₀z : b₀ = z u₀ := (hzH u₀ b₀ hb₀).symm
            have hHs_disj : ∀ x ∈ B_minus, ¬ H_star.mem x := by
              intro x hx hmem
              have hx_u₀ := hmem u₀ b₀ hb₀
              have hmemA := (Finset.mem_filter.mp hx).2.2 u₀ hu₀I
              exact (Finset.mem_erase.mp hmemA).1 (hx_u₀.trans hb₀z)
            -- Hence `A.erase H_star` covers `B_minus`
            have hcov_Bm : B_minus ⊆ (A.erase H_star).biUnion fun H => B_minus.filter H.mem := by
              intro x hx
              obtain ⟨H, hHA, hHmem⟩ := hA.1 x
              have hne : H ≠ H_star := fun h => hHs_disj x hx (h ▸ hHmem)
              exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_erase.mpr ⟨hne, hHA⟩,
                Finset.mem_filter.mpr ⟨hx, hHmem⟩⟩
            -- Every `H ∈ A.erase H_star` intersecting `B_minus` has `2 ≤ (H.fixed ∩ I).card`
            have hcard_mul : ∀ H ∈ A.erase H_star, (B_minus.filter H.mem).card * (C - 1) ^ 2 ≤ B_minus.card := by
              intro H hHA
              by_cases hne : (B_minus.filter H.mem).Nonempty
              · obtain ⟨x, hx⟩ := hne
                rcases Finset.mem_filter.mp hx with ⟨hxB, hxH⟩
                rcases Finset.mem_filter.mp hxB with ⟨_, hxout, hxin⟩
                have hHout : ∀ u ∉ I, H u = none ∨ H u = some (z u) := by
                  intro u hu
                  cases hHu : H u with
                  | none => exact Or.inl rfl
                  | some b => exact Or.inr (congrArg some ((hxH u b hHu).symm.trans (hxout u hu)))
                have h2 : 2 ≤ (H.fixed ∩ I).card := by
                  by_contra hlt2
                  have hle1 : (H.fixed ∩ I).card ≤ 1 := by omega
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
                  · -- `H.fixed ∩ I = ∅` implies `H.mem z`, contradicting `hzpriv`!
                    have hempty : H.fixed ∩ I = ∅ := Finset.card_eq_zero.mp h0
                    have hHz : H.mem z := by
                      intro u b hHu
                      by_cases huI : u ∈ I
                      · exfalso
                        have : u ∈ H.fixed ∩ I := Finset.mem_inter.mpr ⟨mem_fixed_iff.mpr (by simp [hHu]), huI⟩
                        rw [hempty] at this; exact Finset.notMem_empty _ this
                      · rcases hHout u huI with hnone | hsome
                        · simp [hnone] at hHu
                        · rw [hHu] at hsome; exact (Option.some.inj hsome).symm
                    rcases Finset.mem_erase.mp hHA with ⟨hneH, hHAmem⟩
                    exact hzpriv H hHAmem hneH hHz
                  · -- `(H.fixed ∩ I).card = 1` contradicts `¬ hex`!
                    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
                    have hvmem : v ∈ H.fixed ∩ I := by rw [hv]; exact Finset.mem_singleton_self v
                    rcases Finset.mem_inter.mp hvmem with ⟨hvF, hvI⟩
                    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (mem_fixed_iff.mp hvF)
                    have hxa : x v = a := hxH v a ha
                    have hamem : a ∈ (rem' v).erase (z v) := hxa ▸ hxin v hvI
                    exact hex ⟨v, hvI, a, hamem, H, hHA, hHout, hv, ha⟩
                exact card_hplane_inter_box_mul_sq_le I z A_minus hAm_ge h2
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_mul]
                exact Nat.zero_le _
            have htot : B_minus.card * (C - 1) ^ 2 ≤ A.card * B_minus.card := by
              calc B_minus.card * (C - 1) ^ 2
                  ≤ ((A.erase H_star).biUnion fun H => B_minus.filter H.mem).card * (C - 1) ^ 2 :=
                    Nat.mul_le_mul_right _ (Finset.card_le_card hcov_Bm)
                _ ≤ (∑ H ∈ A.erase H_star, (B_minus.filter H.mem).card) * (C - 1) ^ 2 :=
                    Nat.mul_le_mul_right _ Finset.card_biUnion_le
                _ = ∑ H ∈ A.erase H_star, ((B_minus.filter H.mem).card * (C - 1) ^ 2) :=
                    Finset.sum_mul _ _ _
                _ ≤ ∑ _H ∈ A.erase H_star, B_minus.card := Finset.sum_le_sum hcard_mul
                _ = (A.erase H_star).card * B_minus.card := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ A.card * B_minus.card := Nat.mul_le_mul_right _ (Finset.card_erase_le)
            have hle : (C - 1) ^ 2 ≤ A.card :=
              Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using htot) hBm_pos
            omega
          -- Pick `v* ∈ I` with `(rem' v*).card ≤ C` and move `v*` into `W`!
          obtain ⟨v_star, hv_starI, hrem_leC⟩ := hex_small
          have hv_starV : v_star ∈ V_big := (Finset.mem_sdiff.mp hv_starI).1
          have hv_starW : v_star ∉ W := (Finset.mem_sdiff.mp hv_starI).2
          have hW'V : insert v_star W ⊆ V_big := Finset.insert_subset hv_starV hWV
          have hI'_eq : V_big \ insert v_star W = I.erase v_star := by
            ext u; simp [I, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          have hI'card : (V_big \ insert v_star W).card ≤ m := by
            rw [hI'_eq]
            have := Finset.card_erase_of_mem hv_starI; omega
          -- Apply outer IH `ihm` to `insert v_star W`!
          obtain ⟨seq', buckets', hnod', hsub', hcov', hbuckA_rec, hcard_rec, hdisj_rec, hprop_rec, hinj_rec⟩ :=
            ihm (insert v_star W) rem' buck' hW'V hI'card
              (fun v hv => hz' v (by rw [hI'_eq] at hv; exact Finset.mem_of_mem_erase hv))
              (fun v hv => hbuckA' v (by rw [hI'_eq] at hv; exact Finset.mem_of_mem_erase hv))
              (fun v hv => hsum' v (by rw [hI'_eq] at hv; exact Finset.mem_of_mem_erase hv))
              (fun v hv H hH => by
                have hvI : v ∈ I := by rw [hI'_eq] at hv; exact Finset.mem_of_mem_erase hv
                rcases hbuckP' v hvI H hH with ⟨ha, hfix, hout⟩
                exact ⟨ha, hfix.trans (Finset.insert_subset_insert v (Finset.subset_insert v_star W)), hout⟩)
              (fun v hv => hinj' v (by rw [hI'_eq] at hv; exact Finset.mem_of_mem_erase hv))
              (fun v hv w hw hne => hdisj' v (by rw [hI'_eq] at hv; exact Finset.mem_of_mem_erase hv)
                w (by rw [hI'_eq] at hw; exact Finset.mem_of_mem_erase hw) hne)
          -- Prepend `v_star` with bucket `buck' v_star`!
          have hv_not_seq' : v_star ∉ seq' := fun h => by
            have := hsub' v_star h
            rw [hI'_eq] at this
            exact (Finset.mem_erase.mp this).1 rfl
          let buckets_fin : ι → Finset (HPlane ι S) := fun v =>
            if v = v_star then buck' v_star else buckets' v
          refine ⟨v_star :: seq', buckets_fin,
            List.nodup_cons.mpr ⟨hv_not_seq', hnod'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hv_starI
            · have := hsub' v hv'; rw [hI'_eq] at this; exact Finset.mem_of_mem_erase this
          · intro v hv
            rcases Finset.mem_inter.mp hv with ⟨hvF, hvI⟩
            by_cases hveq : v = v_star
            · subst hveq; simp
            · have hvI' : v ∈ V_big \ insert v_star W := by
                rw [hI'_eq]; exact Finset.mem_erase.mpr ⟨hveq, hvI⟩
              have := hcov' (Finset.mem_inter.mpr ⟨hvF, hvI'⟩)
              simp only [List.toFinset_cons, Finset.mem_insert]
              exact Or.inr this
          · intro v hv
            dsimp only [buckets_fin]
            split_ifs with hveq
            · subst hveq; exact hbuckA' v hv_starI
            · rcases List.mem_cons.mp hv with rfl | hv'
              · exact absurd rfl hveq
              · exact hbuckA_rec v hv'
          · intro v hv
            dsimp only [buckets_fin]
            split_ifs with hveq
            · subst hveq
              have := hsum' v hv_starI; omega
            · rcases List.mem_cons.mp hv with rfl | hv'
              · exact absurd rfl hveq
              · exact hcard_rec v hv'
          · intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ j' =>
                simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
                  Fin.val_succ, List.getElem_cons_succ, buckets_fin, ↓reduceIte]
                have hne' : seq'[j'.val] ≠ v_star := fun h => hv_not_seq' (h ▸ List.getElem_mem j'.isLt)
                rw [ite_eq_right hne']
                -- Every `H ∈ buck' v_star` has `H v_star = some a` with `a ≠ z v_star`,
                -- whereas every `H ∈ buckets' (seq'[j'])` has `H v_star = none ∨ H v_star = some (z v_star)`!
                rw [Finset.disjoint_left]
                intro H hH1 hH2
                rcases hbuckP' v_star hv_starI H hH1 with ⟨⟨a, hHa, hanot⟩, _, _⟩
                have haz : a ≠ z v_star := fun h => hanot (h ▸ hz' v_star hv_starI)
                rcases hprop_rec ⟨j'.val, j'.isLt⟩ H hH2 with ⟨_, _, hout⟩
                rcases hout v_star hv_starV hne'.symm with hnone | hsome
                · simp [hnone] at hHa
                · rw [hHa] at hsome; exact haz (Option.some.inj hsome)
            | succ i' =>
              cases j using Fin.cases with
              | zero =>
                simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
                  Fin.val_succ, List.getElem_cons_succ, buckets_fin, ↓reduceIte]
                have hne' : seq'[i'.val] ≠ v_star := fun h => hv_not_seq' (h ▸ List.getElem_mem i'.isLt)
                rw [ite_eq_right hne']
                rw [Finset.disjoint_right]
                intro H hH1 hH2
                rcases hbuckP' v_star hv_starI H hH1 with ⟨⟨a, hHa, hanot⟩, _, _⟩
                have haz : a ≠ z v_star := fun h => hanot (h ▸ hz' v_star hv_starI)
                rcases hprop_rec ⟨i'.val, i'.isLt⟩ H hH2 with ⟨_, _, hout⟩
                rcases hout v_star hv_starV hne'.symm with hnone | hsome
                · simp [hnone] at hHa
                · rw [hHa] at hsome; exact haz (Option.some.inj hsome)
              | succ j' =>
                simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, buckets_fin]
                have hnei : seq'[i'.val] ≠ v_star := fun h => hv_not_seq' (h ▸ List.getElem_mem i'.isLt)
                have hnej : seq'[j'.val] ≠ v_star := fun h => hv_not_seq' (h ▸ List.getElem_mem j'.isLt)
                rw [ite_eq_right hnei, ite_eq_right hnej]
                exact hdisj_rec ⟨i'.val, i'.isLt⟩ ⟨j'.val, j'.isLt⟩ (fun h => hij (by
                  apply Fin.ext; exact congrArg (· + 1) (congrArg Fin.val h)))
          · intro i H hH
            cases i using Fin.cases with
            | zero =>
              simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
                buckets_fin, ↓reduceIte, List.take_zero, List.toFinset_nil, Finset.union_empty] at hH ⊢
              rcases hbuckP' v_star hv_starI H hH with ⟨⟨a, hHa, hanot⟩, hfix, hout⟩
              exact ⟨hfix, ⟨a, hHa, fun h => hanot (h ▸ hz' v_star hv_starI)⟩, hout⟩
            | succ i' =>
              simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, buckets_fin] at hH ⊢
              have hnei : seq'[i'.val] ≠ v_star := fun h => hv_not_seq' (h ▸ List.getElem_mem i'.isLt)
              rw [ite_eq_right hnei] at hH
              rcases hprop_rec ⟨i'.val, i'.isLt⟩ H hH with ⟨hfix, hsome, hout⟩
              refine ⟨?_, hsome, hout⟩
              have htake : W ∪ ((v_star :: seq').take (i'.val + 1)).toFinset =
                  insert v_star W ∪ (seq'.take i'.val).toFinset := by
                ext u; simp [List.take_succ_cons, Finset.mem_union, Finset.mem_insert]
              rw [htake]; exact hfix
          · intro v hv
            dsimp only [buckets_fin]
            split_ifs with hveq
            · subst hveq; exact hinj' v hv_starI
            · rcases List.mem_cons.mp hv with rfl | hv'
              · exact absurd rfl hveq
              · exact hinj_rec v hv'

/-- Deterministic slot-budget expansion of a single round `(seq, cnts)`:
for each `i < seq.length`, outputs `cnts[i]` copies of `((seq.take i).toFinset, some seq[i])`,
followed by one copy of `(seq.toFinset, none)` for the anchor. -/
def roundSlots {ι : Type*} [DecidableEq ι] (seq : List ι) (cnts : List ℕ) :
    List (Finset ι × Option ι) :=
  ((List.range seq.length).flatMap fun i =>
    if h : i < seq.length then
      List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
    else []) ++ [(seq.toFinset, none)]

/-- Deterministic slot-budget expansion of all rounds plus the stopped tail. -/
def allSlots {ι : Type*} [DecidableEq ι] (roundSpecs : List (List ι × List ℕ))
    (W_all : Finset ι) (tailLen : ℕ) : List (Finset ι × Option ι) :=
  (roundSpecs.flatMap fun p => roundSlots p.1 p.2) ++ List.replicate tailLen (W_all, none)

/-- Allowed big-coordinate set for a slot `(W, extra)`. -/
def slotAllowed {ι : Type*} [DecidableEq ι] (sl : Finset ι × Option ι) : Finset ι :=
  match sl.2 with
  | some v => insert v sl.1
  | none => sl.1

/-- Total number of hyperplanes revealed in one round spec `(seq, cnts)`. -/
def roundSize {ι : Type*} (p : List ι × List ℕ) : ℕ :=
  ((List.range p.1.length).map fun i => p.2.getD i 0).sum + 1

lemma roundSlots_length {ι : Type*} [DecidableEq ι] (seq : List ι) (cnts : List ℕ) :
    (roundSlots seq cnts).length = roundSize (seq, cnts) := by
  unfold roundSlots roundSize
  rw [List.length_append, List.length_singleton, List.length_flatMap]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi' : i < seq.length := List.mem_range.mp hi
  simp [hi']

lemma allSlots_length {ι : Type*} [DecidableEq ι] (roundSpecs : List (List ι × List ℕ))
    (W_all : Finset ι) (tailLen : ℕ) :
    (allSlots roundSpecs W_all tailLen).length = (roundSpecs.map roundSize).sum + tailLen := by
  unfold allSlots
  rw [List.length_append, List.length_replicate, List.length_flatMap]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun p _ => roundSlots_length p.1 p.2)

/-- Helper: given a single extraction round `(seq, buckets, H_star)` and currently revealed `R ⊆ A`,
build the ordered list of newly revealed hyperplanes `newList` matching `roundSlots seq cnts`! -/
lemma build_round_list {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {A R : Finset (HPlane ι S)} (hRA : R ⊆ A) (V_big : Finset ι) {C : ℕ}
    {H_star : HPlane ι S} (hHsA : H_star ∈ A) (hHsNotR : H_star ∉ R)
    (seq : List ι) (buckets : ι → Finset (HPlane ι S))
    (hnod : seq.Nodup)
    (hseqV : ∀ v ∈ seq, v ∈ V_big)
    (hHs_fix : H_star.fixed ∩ V_big ⊆ seq.toFinset)
    (hbuckA : ∀ v ∈ seq, buckets v ⊆ A.erase H_star)
    (hbuck_card : ∀ v ∈ seq, Fintype.card (S v) ≤ (buckets v).card + C)
    (hdisj : ∀ i j : Fin seq.length, i ≠ j → Disjoint (buckets (seq.get i)) (buckets (seq.get j)))
    (hprop : ∀ i : Fin seq.length, ∀ H ∈ buckets (seq.get i),
      H.fixed ∩ V_big ⊆ insert (seq.get i) (seq.take i.val).toFinset) :
    let cnts : List ℕ := (List.range seq.length).map fun i =>
      if h : i < seq.length then (buckets (seq[i]'h) \ R).card else 0
    let R_new : Finset (HPlane ι S) := R ∪ seq.toFinset.biUnion buckets ∪ {H_star}
    ∃ newList : List (HPlane ι S),
      newList.Nodup ∧
      newList.length = roundSize (seq, cnts) ∧
      (∀ H ∈ newList, H ∈ R_new \ R) ∧
      (∀ H ∈ R_new \ R, H ∈ newList) ∧
      R_new ⊆ A ∧
      R_new.card = R.card + newList.length ∧
      (∀ t (ht : t < newList.length) (hsl : t < (roundSlots seq cnts).length),
        let sl := (roundSlots seq cnts)[t]'hsl
        (newList[t]'ht).fixed ∩ V_big ⊆ slotAllowed sl ∧
        ∑ v ∈ sl.1, Fintype.card (S v) ≤ R.card + t + V_big.card * C) := by
  intro cnts R_new
  -- Build the bucket lists for each `i < seq.length`
  let buckList : ℕ → List (HPlane ι S) := fun i =>
    if h : i < seq.length then (buckets (seq[i]'h) \ R).toList else []
  let prefList : List (HPlane ι S) := (List.range seq.length).flatMap buckList
  let newList : List (HPlane ι S) := prefList ++ [H_star]
  have hcnts_getD : ∀ i (hi : i < seq.length), cnts.getD i 0 = (buckets (seq[i]'hi) \ R).card := by
    intro i hi
    have hlen : i < cnts.length := by simp [cnts, hi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    simp [cnts, hi]
  have hbuckList_len : ∀ i < seq.length, (buckList i).length = cnts.getD i 0 := by
    intro i hi
    rw [hcnts_getD i hi]
    simp [buckList, hi]
  have hnew_len : newList.length = roundSize (seq, cnts) := by
    simp only [newList, prefList, roundSize, List.length_append, List.length_singleton, List.length_flatMap]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun i hi => hbuckList_len i (List.mem_range.mp hi))
  have hdisj_buckList : ∀ i j : ℕ, i < seq.length → j < seq.length → i ≠ j →
      ∀ H, H ∈ buckList i → H ∉ buckList j := by
    intro i j hi hj hij H h1 h2
    simp only [buckList, hi, hj, ↓reduceDIte, Finset.mem_toList, Finset.mem_sdiff] at h1 h2
    exact Finset.disjoint_left.mp (hdisj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))) h1.1 h2.1
  have hpref_nodup : prefList.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i < seq.length := List.mem_range.mp hi
      simp [buckList, hi', Finset.nodup_toList]
    · refine List.nodup_range.imp_of_mem ?_
      intro i j hi hj hij
      exact List.disjoint_left.mpr fun H h1 h2 =>
        hdisj_buckList i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij H h1 h2
  have hHs_not_pref : H_star ∉ prefList := by
    intro hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨i, hi, hHi⟩ := hmem
    have hi' : i < seq.length := List.mem_range.mp hi
    simp only [buckList, hi', ↓reduceDIte, Finset.mem_toList, Finset.mem_sdiff] at hHi
    exact (Finset.mem_erase.mp (hbuckA (seq[i]'hi') (List.getElem_mem hi') hHi.1)).1 rfl
  have hnew_nodup : newList.Nodup := by
    rw [List.nodup_append]
    refine ⟨hpref_nodup, List.nodup_singleton _, ?_⟩
    intro H1 hH1 H2 hH2 heq
    rw [heq, List.mem_singleton.mp hH2] at hH1
    exact hHs_not_pref hH1
  have hmem_iff : ∀ H, H ∈ newList ↔ H ∈ R_new \ R := by
    intro H
    simp only [newList, prefList, R_new, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_singleton, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro (⟨i, hi, hHi⟩ | rfl)
      · simp only [buckList, hi, ↓reduceDIte, Finset.mem_toList, Finset.mem_sdiff] at hHi
        exact ⟨Or.inl (Or.inr ⟨seq[i]'hi, List.getElem_mem hi, hHi.1⟩), hHi.2⟩
      · exact ⟨Or.inr rfl, hHsNotR⟩
    · rintro ⟨(hR | ⟨v, hv, hHv⟩) | rfl, hnotR⟩
      · exact absurd hR hnotR
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        exact Or.inl ⟨i, hi, by simp [buckList, hi, hHv, hnotR]⟩
      · exact Or.inr rfl
  have hRnew_sub : R_new ⊆ A := by
    intro H hH
    simp only [R_new, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
      Finset.mem_singleton] at hH
    rcases hH with (hR | ⟨v, hv, hHv⟩) | rfl
    · exact hRA hR
    · exact Finset.mem_of_mem_erase (hbuckA v hv hHv)
    · exact hHsA
  have hcard_Rnew : R_new.card = R.card + newList.length := by
    have hRsub : R ⊆ R_new := Finset.subset_union_left.trans Finset.subset_union_left
    have h1 := Finset.card_sdiff_add_card_eq_card hRsub
    have h2 : newList.toFinset = R_new \ R := by
      ext H; rw [List.mem_toFinset, hmem_iff]
    have h3 : (R_new \ R).card = newList.length := by
      rw [← h2, List.toFinset_card_of_nodup hnew_nodup]
    omega
  -- Prove the slot-by-slot invariant!
  -- First, for any prefix `i ≤ seq.length`, bound `∑ v ∈ (seq.take i).toFinset, |S v|`!
  have hpref_cost : ∀ i ≤ seq.length,
      ∑ v ∈ (seq.take i).toFinset, Fintype.card (S v) ≤
        R.card + ((List.range i).map fun j => (buckList j).length).sum + V_big.card * C := by
    intro i hi
    have htake_nodup : (seq.take i).Nodup := hnod.sublist (List.take_sublist i seq)
    have htake_sub : (seq.take i).toFinset ⊆ V_big := fun v hv =>
      hseqV v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have htake_card : (seq.take i).toFinset.card ≤ V_big.card := Finset.card_le_card htake_sub
    have hsum1 : ∑ v ∈ (seq.take i).toFinset, Fintype.card (S v) ≤
        (∑ v ∈ (seq.take i).toFinset, (buckets v).card) + (seq.take i).toFinset.card * C := by
      calc ∑ v ∈ (seq.take i).toFinset, Fintype.card (S v)
          ≤ ∑ v ∈ (seq.take i).toFinset, ((buckets v).card + C) :=
            Finset.sum_le_sum fun v hv => hbuck_card v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
        _ = (∑ v ∈ (seq.take i).toFinset, (buckets v).card) + (seq.take i).toFinset.card * C := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    -- Split each `buckets v` into `(buckets v ∩ R) ∪ (buckets v \ R)`!
    have hdisj_take : ((seq.take i).toFinset : Set ι).PairwiseDisjoint buckets := by
      intro u hu v hv huv
      obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (List.mem_toFinset.mp hu))
      obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (List.mem_toFinset.mp hv))
      exact hdisj ⟨iu, hiu⟩ ⟨iv, hiv⟩ (fun h => huv (by
        have hval : iu = iv := congrArg Fin.val h
        subst hval; rfl))
    have hsum_R : ∑ v ∈ (seq.take i).toFinset, (buckets v ∩ R).card ≤ R.card := by
      rw [← Finset.card_biUnion (fun u hu v hv huv =>
        (hdisj_take hu hv huv).mono Finset.inter_subset_left Finset.inter_subset_left)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    have hsum_new : ∑ v ∈ (seq.take i).toFinset, (buckets v \ R).card =
        ((List.range i).map fun j => (buckList j).length).sum := by
      rw [List.sum_toFinset _ htake_nodup]
      have hmap : (seq.take i).map (fun v => (buckets v \ R).card) =
          (List.range i).map fun j => (buckList j).length := by
        refine List.ext_getElem ?_ ?_
        · simp [hi]
        · intro j hj1 hj2
          have hj_i : j < i := by simpa using hj2
          have hj_len : j < seq.length := lt_of_lt_of_le hj_i hi
          simp [List.getElem_take, buckList, hj_len]
      rw [hmap]
    have hsplit : ∑ v ∈ (seq.take i).toFinset, (buckets v).card =
        (∑ v ∈ (seq.take i).toFinset, (buckets v ∩ R).card) +
        (∑ v ∈ (seq.take i).toFinset, (buckets v \ R).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact (Finset.card_inter_add_card_sdiff (buckets v) R).symm
    have hmulC : (seq.take i).toFinset.card * C ≤ V_big.card * C := Nat.mul_le_mul_right C htake_card
    omega
  -- Match each index `t < newList.length` with its corresponding slot in `roundSlots seq cnts`
  have hslot_match : ∀ t (ht : t < newList.length) (hsl : t < (roundSlots seq cnts).length),
      let sl := (roundSlots seq cnts)[t]'hsl
      (newList[t]'ht).fixed ∩ V_big ⊆ slotAllowed sl ∧
      ∑ v ∈ sl.1, Fintype.card (S v) ≤ R.card + t + V_big.card * C := by
    intro t ht hsl
    by_cases ht_pref : t < prefList.length
    · -- `t` falls inside `prefList = (List.range seq.length).flatMap buckList`
      have hflat : ∀ (n : ℕ) (hn : n ≤ seq.length),
          ∀ t (ht1 : t < ((List.range n).flatMap buckList).length),
          let S_n := (List.range n).flatMap fun i =>
            if h : i < seq.length then
              List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
            else []
          ∃ (i : ℕ) (hi : i < n),
            ((List.range i).map fun j => (buckList j).length).sum ≤ t ∧
            (((List.range n).flatMap buckList)[t]'ht1) ∈ buckList i ∧
            (S_n[t]'(by
              have hlen : S_n.length = ((List.range n).flatMap buckList).length := by
                simp only [S_n, List.length_flatMap]
                refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
                have hj' : j < seq.length := lt_of_lt_of_le (List.mem_range.mp hj) hn
                simp [hj', hbuckList_len j hj']
              rw [hlen]; exact ht1)) = ((seq.take i).toFinset, some (seq[i]'(lt_of_lt_of_le hi hn))) := by
        intro n
        induction n with
        | zero => intro _ t ht1; simp at ht1
        | succ n ihn =>
          intro hn t ht1
          have hn' : n < seq.length := hn
          have hL_eq : (List.range (n + 1)).flatMap buckList =
              ((List.range n).flatMap buckList) ++ buckList n := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hS_eq : ((List.range (n + 1)).flatMap fun i =>
                if h : i < seq.length then
                  List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
                else []) =
              ((List.range n).flatMap fun i =>
                if h : i < seq.length then
                  List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
                else []) ++ List.replicate (cnts.getD n 0) ((seq.take n).toFinset, some (seq[n]'hn')) := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, dite_eq_left hn']
          have hlen_n : ((List.range n).flatMap fun i =>
                if h : i < seq.length then
                  List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
                else []).length = ((List.range n).flatMap buckList).length := by
            simp only [List.length_flatMap]
            refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
            have hj' : j < seq.length := lt_of_lt_of_le (List.mem_range.mp hj) (by omega)
            simp [hj', hbuckList_len j hj']
          by_cases hlt : t < ((List.range n).flatMap buckList).length
          · obtain ⟨i, hi, hsum, hmem, hslot⟩ := ihn (by omega) t hlt
            refine ⟨i, by omega, hsum, ?_, ?_⟩
            · simp only [hL_eq, List.getElem_append_left hlt]; exact hmem
            · have hltS : t < ((List.range n).flatMap fun i =>
                  if h : i < seq.length then
                    List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
                  else []).length := by omega
              simp only [hS_eq]
              rw [List.getElem_append_left hltS]
              exact hslot
          · refine ⟨n, Nat.lt_succ_self n, ?_, ?_, ?_⟩
            · rw [← List.length_flatMap]; omega
            · have hgeL : ((List.range n).flatMap buckList).length ≤ t := by omega
              have hlt2 : t - ((List.range n).flatMap buckList).length < (buckList n).length := by
                rw [hL_eq, List.length_append] at ht1; omega
              simp only [hL_eq]
              rw [List.getElem_append_right hgeL]
              exact List.getElem_mem hlt2
            · have hgeS : ((List.range n).flatMap fun i =>
                  if h : i < seq.length then
                    List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
                  else []).length ≤ t := by omega
              simp only [hS_eq]
              rw [List.getElem_append_right hgeS]
              exact List.getElem_replicate _
      obtain ⟨i, hi, hsum_le, hmem_bi, hslot_eq⟩ := hflat seq.length le_rfl t ht_pref
      have hnew_eq : newList[t]'ht = prefList[t]'ht_pref := List.getElem_append_left ht_pref
      have hSlen : ((List.range seq.length).flatMap fun i =>
            if h : i < seq.length then
              List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
            else []).length = prefList.length := by
        simp only [prefList, List.length_flatMap]
        refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        have hj' : j < seq.length := List.mem_range.mp hj
        simp [hj', hbuckList_len j hj']
      have hround_eq : (roundSlots seq cnts)[t]'hsl =
          ((seq.take i).toFinset, some (seq[i]'hi)) := by
        unfold roundSlots at hsl ⊢
        have hltS : t < ((List.range seq.length).flatMap fun i =>
            if h : i < seq.length then
              List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
            else []).length := by omega
        rw [List.getElem_append_left hltS]
        exact hslot_eq
      dsimp only
      rw [hround_eq, hnew_eq]
      simp only [buckList, hi, ↓reduceDIte, Finset.mem_toList, Finset.mem_sdiff] at hmem_bi
      refine ⟨hprop ⟨i, hi⟩ _ hmem_bi.1, ?_⟩
      dsimp only
      have hc := hpref_cost i hi.le
      omega
    · -- `t = prefList.length`, the anchor `H_star`!
      have ht_eq : t = prefList.length := by
        simp only [newList, List.length_append, List.length_singleton] at ht; omega
      have hnew_eq : newList[t]'ht = H_star := by
        simp only [newList, List.getElem_append_right (by omega : prefList.length ≤ t)]
        have hzero : t - prefList.length = 0 := by omega
        simp [hzero]
      have hSlen : ((List.range seq.length).flatMap fun i =>
            if h : i < seq.length then
              List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
            else []).length = prefList.length := by
        simp only [prefList, List.length_flatMap]
        refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        have hj' : j < seq.length := List.mem_range.mp hj
        simp [hj', hbuckList_len j hj']
      have hround_eq : (roundSlots seq cnts)[t]'hsl = (seq.toFinset, none) := by
        unfold roundSlots at hsl ⊢
        have hgeS : ((List.range seq.length).flatMap fun i =>
            if h : i < seq.length then
              List.replicate (cnts.getD i 0) ((seq.take i).toFinset, some (seq[i]'h))
            else []).length ≤ t := by omega
        rw [List.getElem_append_right hgeS]
        simp
      dsimp only
      rw [hround_eq, hnew_eq]
      refine ⟨hHs_fix, ?_⟩
      dsimp only
      have hc := hpref_cost seq.length le_rfl
      have htake_all : seq.take seq.length = seq := List.take_length
      have hsum_all : ((List.range seq.length).map fun j => (buckList j).length).sum = prefList.length := by
        simp [prefList, List.length_flatMap]
      rw [htake_all, hsum_all] at hc
      omega
  exact ⟨newList, hnew_nodup, hnew_len, fun H hH => (hmem_iff H).mp hH, fun H hH => (hmem_iff H).mpr hH,
    hRnew_sub, hcard_Rnew, hslot_match⟩

/-- **Iterated Round Decomposition** (Complete Flat-Slot Form):
Given a minimal hyperplane cover `A` of size `k`, big coordinates `V_big`, `2 ≤ C` with `k < (C - 1)^2`,
and round threshold `K ≥ 1`, produces `(roundSpecs, R_card, W_all, ordA)` such that:
1. `roundSpecs.length * K ≤ R_card` and `R_card = (roundSpecs.map roundSize).sum ≤ A.card`,
2. every `(seq, cnts) ∈ roundSpecs` has `seq.Nodup`, `∀ v ∈ seq, v ∈ V_big`, `cnts.length = seq.length`,
   and `∀ c ∈ cnts, c ≤ A.card`,
3. `W_all ⊆ V_big`,
4. `ordA : List (HPlane ι S)` has `ordA.Nodup`, `ordA.length = A.card`, `ordA.toFinset = A`,
5. for every `t < A.card`, letting `sl := (allSlots roundSpecs W_all (A.card - R_card))[t]`:
   - `(ordA[t]).fixed ∩ V_big ⊆ slotAllowed sl`,
   - if `t < R_card`, `∑ v ∈ sl.1, |S v| ≤ t + V_big.card * C`,
   - if `R_card ≤ t`, `∑ v ∈ sl.1, |S v| ≤ R_card + V_big.card * (C + K) + V_big.card ^ 2`! -/
theorem iterated_round_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {A : Finset (HPlane ι S)} (hA : IsMinCover A)
    (V_big : Finset ι) {C K : ℕ} (hC2 : 2 ≤ C) (hCsq : A.card < (C - 1) ^ 2) (hK1 : 1 ≤ K) :
    ∃ (roundSpecs : List (List ι × List ℕ)) (R_card : ℕ) (W_all : Finset ι) (ordA : List (HPlane ι S)),
      roundSpecs.length * K ≤ R_card ∧
      R_card = (roundSpecs.map roundSize).sum ∧
      R_card ≤ A.card ∧
      (∀ p ∈ roundSpecs, p.1.Nodup ∧ (∀ v ∈ p.1, v ∈ V_big) ∧ p.2.length = p.1.length ∧ ∀ c ∈ p.2, c ≤ A.card) ∧
      W_all ⊆ V_big ∧
      ordA.Nodup ∧
      ordA.length = A.card ∧
      ordA.toFinset = A ∧
      (∀ t (hsl : t < (allSlots roundSpecs W_all (A.card - R_card)).length) (hord : t < ordA.length),
        let sl := (allSlots roundSpecs W_all (A.card - R_card))[t]'hsl
        (ordA[t]'hord).fixed ∩ V_big ⊆ slotAllowed sl ∧
        (t < R_card → ∑ v ∈ sl.1, Fintype.card (S v) ≤ t + V_big.card * C) ∧
        (R_card ≤ t → ∑ v ∈ sl.1, Fintype.card (S v) ≤ R_card + V_big.card * (C + K) + V_big.card ^ 2)) := by
  -- Strong induction on `(A \ R).card` maintaining accumulated `(roundSpecs, revList)` covering `R ⊆ A`!
  suffices hloop : ∀ (remN : ℕ) (R : Finset (HPlane ι S))
      (roundSpecs : List (List ι × List ℕ)) (revList : List (HPlane ι S)),
      R ⊆ A →
      (A \ R).card ≤ remN →
      roundSpecs.length * K ≤ R.card →
      R.card = (roundSpecs.map roundSize).sum →
      (∀ p ∈ roundSpecs, p.1.Nodup ∧ (∀ v ∈ p.1, v ∈ V_big) ∧ p.2.length = p.1.length ∧ ∀ c ∈ p.2, c ≤ A.card) →
      revList.Nodup ∧ revList.length = R.card ∧ revList.toFinset = R →
      (∀ t (hsl : t < (roundSpecs.flatMap fun p => roundSlots p.1 p.2).length) (hrev : t < revList.length),
        let sl := (roundSpecs.flatMap fun p => roundSlots p.1 p.2)[t]'hsl
        (revList[t]'hrev).fixed ∩ V_big ⊆ slotAllowed sl ∧
        ∑ v ∈ sl.1, Fintype.card (S v) ≤ t + V_big.card * C) →
      ∃ (roundSpecs' : List (List ι × List ℕ)) (R_card : ℕ) (W_all : Finset ι) (ordA : List (HPlane ι S)),
        roundSpecs'.length * K ≤ R_card ∧
        R_card = (roundSpecs'.map roundSize).sum ∧
        R_card ≤ A.card ∧
        (∀ p ∈ roundSpecs', p.1.Nodup ∧ (∀ v ∈ p.1, v ∈ V_big) ∧ p.2.length = p.1.length ∧ ∀ c ∈ p.2, c ≤ A.card) ∧
        W_all ⊆ V_big ∧
        ordA.Nodup ∧
        ordA.length = A.card ∧
        ordA.toFinset = A ∧
        (∀ t (hsl : t < (allSlots roundSpecs' W_all (A.card - R_card)).length) (hord : t < ordA.length),
          let sl := (allSlots roundSpecs' W_all (A.card - R_card))[t]'hsl
          (ordA[t]'hord).fixed ∩ V_big ⊆ slotAllowed sl ∧
          (t < R_card → ∑ v ∈ sl.1, Fintype.card (S v) ≤ t + V_big.card * C) ∧
          (R_card ≤ t → ∑ v ∈ sl.1, Fintype.card (S v) ≤ R_card + V_big.card * (C + K) + V_big.card ^ 2)) by
    exact hloop A.card ∅ [] [] (Finset.empty_subset _) (by simp) (by simp) (by simp)
      (by simp) ⟨List.nodup_nil, by simp, by simp⟩ (fun t hsl _ => by simp at hsl)
  intro remN
  induction remN using Nat.strong_induction_on with
  | _ remN ih =>
    intro R roundSpecs revList hRA hrem hlenK hRsum hspecs ⟨hrev_nod, hrev_len, hrev_fin⟩ hrev_inv
    -- For every `H_star ∈ A \ R`, pick its canonical private point and `single_path_extract`
    have hextract : ∀ H_star ∈ A \ R,
        ∃ (z : (i : ι) → S i) (seq : List ι) (buckets : ι → Finset (HPlane ι S)),
          seq.Nodup ∧
          (∀ v ∈ seq, v ∈ V_big) ∧
          H_star.fixed ∩ V_big ⊆ seq.toFinset ∧
          (∀ v ∈ seq, buckets v ⊆ A.erase H_star) ∧
          (∀ v ∈ seq, Fintype.card (S v) ≤ (buckets v).card + C) ∧
          (∀ i j : Fin seq.length, i ≠ j → Disjoint (buckets (seq.get i)) (buckets (seq.get j))) ∧
          (∀ i : Fin seq.length, ∀ H ∈ buckets (seq.get i),
            H.fixed ∩ V_big ⊆ insert (seq.get i) (seq.take i.val).toFinset ∧
            (H (seq.get i)).isSome ∧
            (∀ u ∈ V_big, u ≠ seq.get i → H u = none ∨ H u = some (z u))) ∧
          (∀ v ∈ seq, Set.InjOn (fun H : HPlane ι S => H v) (buckets v)) := by
      intro H_star hHs
      have hHsA : H_star ∈ A := (Finset.mem_sdiff.mp hHs).1
      obtain ⟨z, hzH, hzpriv⟩ := hA.2 H_star hHsA
      obtain ⟨seq, buckets, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        single_path_extract hA V_big hC2 hCsq hHsA z hzH hzpriv
      exact ⟨z, seq, buckets, h1, h2, h3, h4, h5, h6, h7, h8⟩
    -- Check if any `H_star ∈ A \ R` yields a round with `≥ K` newly revealed hyperplanes!
    by_cases hbig_round : ∃ H_star ∈ A \ R, ∃ (seq : List ι) (buckets : ι → Finset (HPlane ι S)),
        seq.Nodup ∧ (∀ v ∈ seq, v ∈ V_big) ∧ H_star.fixed ∩ V_big ⊆ seq.toFinset ∧
        (∀ v ∈ seq, buckets v ⊆ A.erase H_star) ∧
        (∀ v ∈ seq, Fintype.card (S v) ≤ (buckets v).card + C) ∧
        (∀ i j : Fin seq.length, i ≠ j → Disjoint (buckets (seq.get i)) (buckets (seq.get j))) ∧
        (∀ i : Fin seq.length, ∀ H ∈ buckets (seq.get i),
          H.fixed ∩ V_big ⊆ insert (seq.get i) (seq.take i.val).toFinset) ∧
        K ≤ ((R ∪ seq.toFinset.biUnion buckets ∪ {H_star}) \ R).card
    · obtain ⟨H_star, hHs, seq, buckets, hnod, hseqV, hHs_fix, hbuckA, hbuck_card, hdisj, hprop, hgeK⟩ := hbig_round
      rcases Finset.mem_sdiff.mp hHs with ⟨hHsA, hHsNotR⟩
      let cnts : List ℕ := (List.range seq.length).map fun i =>
        if h : i < seq.length then (buckets (seq[i]'h) \ R).card else 0
      let R_new : Finset (HPlane ι S) := R ∪ seq.toFinset.biUnion buckets ∪ {H_star}
      obtain ⟨newList, hnew_nod, hnew_len, hnew_in, hnew_cov, hRnew_sub, hRnew_card, hnew_inv⟩ :=
        build_round_list hRA V_big hHsA hHsNotR seq buckets hnod hseqV hHs_fix hbuckA hbuck_card hdisj hprop
      have hnew_geK : K ≤ newList.length := by
        have h1 : newList.toFinset = R_new \ R := by
          ext H; rw [List.mem_toFinset]; exact ⟨hnew_in H, hnew_cov H⟩
        rw [← List.toFinset_card_of_nodup hnew_nod, h1]
        exact hgeK
      have hrem_lt : (A \ R_new).card < remN := by
        have h1 := Finset.card_sdiff_add_card_eq_card hRA
        have h2 : (A \ R_new).card + R_new.card = A.card := Finset.card_sdiff_add_card_eq_card hRnew_sub
        have h3 : R_new.card = R.card + newList.length := hRnew_card
        omega
      let roundSpecs' := roundSpecs ++ [(seq, cnts)]
      let revList' := revList ++ newList
      have hRnew_sum : R_new.card = (roundSpecs'.map roundSize).sum := by
        simp only [roundSpecs', List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        rw [hRnew_card, hRsum, hnew_len]
      have hlenK' : roundSpecs'.length * K ≤ R_new.card := by
        simp only [roundSpecs', List.length_append, List.length_singleton]
        rw [hRnew_card, Nat.add_mul, one_mul]
        omega
      have hspecs' : ∀ p ∈ roundSpecs', p.1.Nodup ∧ (∀ v ∈ p.1, v ∈ V_big) ∧
          p.2.length = p.1.length ∧ ∀ c ∈ p.2, c ≤ A.card := by
        intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hspecs p hp1
        · rw [List.mem_singleton.mp hp2]
          refine ⟨hnod, hseqV, by simp [cnts], ?_⟩
          intro c hc
          simp only [cnts, List.mem_map, List.mem_range] at hc
          obtain ⟨i, hi, rfl⟩ := hc
          simp only [hi, ↓reduceDIte]
          exact (Finset.card_le_card (Finset.sdiff_subset.trans
            ((hbuckA (seq[i]'hi) (List.getElem_mem hi)).trans (Finset.erase_subset _ _))))
      have hrev'_nod : revList'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hrev_nod, hnew_nod, ?_⟩
        intro H1 h1 H2 h2 heq
        subst heq
        have hR : H1 ∈ R := hrev_fin ▸ List.mem_toFinset.mpr h1
        exact (Finset.mem_sdiff.mp (hnew_in H1 h2)).2 hR
      have hrev'_len : revList'.length = R_new.card := by
        rw [List.length_append, hrev_len, hRnew_card]
      have hrev'_fin : revList'.toFinset = R_new := by
        ext H
        rw [List.mem_toFinset, List.mem_append]
        constructor
        · rintro (h1 | h2)
          · have hHR : H ∈ R := hrev_fin ▸ List.mem_toFinset.mpr h1
            exact (Finset.subset_union_left.trans Finset.subset_union_left) hHR
          · exact (Finset.mem_sdiff.mp (hnew_in H h2)).1
        · intro hH
          by_cases hHR : H ∈ R
          · exact Or.inl (List.mem_toFinset.mp (hrev_fin.symm ▸ hHR))
          · exact Or.inr (hnew_cov H (Finset.mem_sdiff.mpr ⟨hH, hHR⟩))
      have hrev'_inv : ∀ t (hsl : t < (roundSpecs'.flatMap fun p => roundSlots p.1 p.2).length)
          (hrev : t < revList'.length),
          let sl := (roundSpecs'.flatMap fun p => roundSlots p.1 p.2)[t]'hsl
          (revList'[t]'hrev).fixed ∩ V_big ⊆ slotAllowed sl ∧
          ∑ v ∈ sl.1, Fintype.card (S v) ≤ t + V_big.card * C := by
        intro t hsl hrev
        have hflat_eq : (roundSpecs'.flatMap fun p => roundSlots p.1 p.2) =
            (roundSpecs.flatMap fun p => roundSlots p.1 p.2) ++ roundSlots seq cnts := by
          simp [roundSpecs', List.flatMap_append]
        have hflat_len : (roundSpecs.flatMap fun p => roundSlots p.1 p.2).length = R.card := by
          rw [List.length_flatMap]
          have : (roundSpecs.map fun p => (roundSlots p.1 p.2).length) = roundSpecs.map roundSize :=
            List.map_congr_left fun p _ => roundSlots_length p.1 p.2
          rw [this, hRsum]
        by_cases hlt : t < R.card
        · dsimp only
          have hlt_flat : t < (roundSpecs.flatMap fun p => roundSlots p.1 p.2).length := by omega
          have hlt_rev : t < revList.length := by omega
          simp only [hflat_eq, revList']
          rw [List.getElem_append_left hlt_flat, List.getElem_append_left hlt_rev]
          exact hrev_inv t hlt_flat hlt_rev
        · have hge_flat : (roundSpecs.flatMap fun p => roundSlots p.1 p.2).length ≤ t := by omega
          have hge_rev : revList.length ≤ t := by omega
          have ht2 : t - R.card < newList.length := by
            have : revList'.length = R.card + newList.length := by rw [hrev'_len, hRnew_card]
            omega
          have hsl2 : t - R.card < (roundSlots seq cnts).length := by
            rw [roundSlots_length, ← hnew_len]; exact ht2
          dsimp only
          simp only [hflat_eq, revList']
          rw [List.getElem_append_right hge_flat, List.getElem_append_right hge_rev]
          simp only [hflat_len, hrev_len]
          have hni := hnew_inv (t - R.card) ht2 hsl2
          refine ⟨hni.1, ?_⟩
          have hcost : ∑ v ∈ ((roundSlots seq cnts)[t - R.card]'hsl2).1, Fintype.card (S v) ≤
              R.card + (t - R.card) + V_big.card * C := hni.2
          omega
      exact ih (A \ R_new).card hrem_lt R_new roundSpecs' revList'
        hRnew_sub le_rfl hlenK' hRnew_sum hspecs' ⟨hrev'_nod, hrev'_len, hrev'_fin⟩ hrev'_inv
    · -- Stopped state! Every `H_star ∈ A \ R` reveals `< K` new hyperplanes!
      set U := A \ R
      set W_all := U.biUnion fun H => H.fixed ∩ V_big
      have hWall_sub : W_all ⊆ V_big := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
      -- For each `v ∈ W_all`, extract `E(v) ⊆ R` with `|S v| ≤ |E(v)| + C + K`, injective on `v`,
      -- and at most 1 value on every other `u ∈ V_big \ {v}`!
      have hex_E : ∀ v ∈ W_all,
          ∃ (E : Finset (HPlane ι S)) (z : (i : ι) → S i),
            E ⊆ R ∧
            Fintype.card (S v) ≤ E.card + C + K ∧
            (∀ H ∈ E, (H v).isSome ∧ ∀ u ∈ V_big, u ≠ v → H u = none ∨ H u = some (z u)) ∧
            Set.InjOn (fun H : HPlane ι S => H v) E := by
        intro v hv
        obtain ⟨H_star, hHsU, hvfix⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨z, seq, buckets, hnod, hseqV, hHs_fix, hbuckA, hbuck_card, hdisj, hprop, hinj⟩ :=
          hextract H_star hHsU
        have hvseq : v ∈ seq := List.mem_toFinset.mp (hHs_fix hvfix)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvseq
        -- Since `hbig_round` is false, `((R ∪ seq.toFinset.biUnion buckets ∪ {H_star}) \ R).card < K`!
        have hltK : ((R ∪ seq.toFinset.biUnion buckets ∪ {H_star}) \ R).card < K := by
          by_contra hge
          push Not at hge
          exact hbig_round ⟨H_star, hHsU, seq, buckets, hnod, hseqV, hHs_fix, hbuckA, hbuck_card,
            hdisj, fun j H hH => (hprop j H hH).1, hge⟩
        have hsdiff_sub : buckets (seq[i]'hi) \ R ⊆ (R ∪ seq.toFinset.biUnion buckets ∪ {H_star}) \ R := by
          intro H hH
          rcases Finset.mem_sdiff.mp hH with ⟨hHb, hHnotR⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨seq[i]'hi, List.mem_toFinset.mpr hvseq, hHb⟩)), hHnotR⟩
        have hnew_ltK : (buckets (seq[i]'hi) \ R).card < K :=
          lt_of_le_of_lt (Finset.card_le_card hsdiff_sub) hltK
        have hsplit := Finset.card_inter_add_card_sdiff (buckets (seq[i]'hi)) R
        have hcard_v := hbuck_card (seq[i]'hi) hvseq
        refine ⟨buckets (seq[i]'hi) ∩ R, z, Finset.inter_subset_right, by omega, ?_,
          (hinj (seq[i]'hi) hvseq).mono Finset.inter_subset_left⟩
        intro H hH
        have h1 := hprop ⟨i, hi⟩ H (Finset.mem_inter.mp hH).1
        exact ⟨h1.2.1, h1.2.2⟩
      -- Choose `E : ι → Finset (HPlane ι S)` on `W_all` without needing a dummy `z` outside `W_all`
      let E : ι → Finset (HPlane ι S) := fun v =>
        if h : v ∈ W_all then (hex_E v h).choose else ∅
      have hE_spec : ∀ v (hv : v ∈ W_all),
          ∃ z : (i : ι) → S i,
            E v ⊆ R ∧
            Fintype.card (S v) ≤ (E v).card + C + K ∧
            (∀ H ∈ E v, (H v).isSome ∧ ∀ u ∈ V_big, u ≠ v → H u = none ∨ H u = some (z u)) ∧
            Set.InjOn (fun H : HPlane ι S => H v) (E v) := by
        intro v hv
        simp only [E, dite_eq_left hv]
        exact (hex_E v hv).choose_spec
      -- Pairwise intersection bound: for distinct `v, u ∈ W_all`, `|(E v) ∩ (E u)| ≤ 1`!
      have hpair : ∀ v ∈ W_all, ∀ u ∈ W_all, v ≠ u → ((E v) ∩ (E u)).card ≤ 1 := by
        intro v hv u hu hvu
        obtain ⟨zv, _, _, hEv_prop, hEv_inj⟩ := hE_spec v hv
        obtain ⟨zu, _, _, hEu_prop, _⟩ := hE_spec u hu
        rw [Finset.card_le_one]
        intro H1 hH1 H2 hH2
        rcases Finset.mem_inter.mp hH1 with ⟨h1v, h1u⟩
        rcases Finset.mem_inter.mp hH2 with ⟨h2v, h2u⟩
        have h1_eq : H1 v = some (zu v) := by
          have hs := (hEv_prop H1 h1v).1
          rcases (hEu_prop H1 h1u).2 v (hWall_sub hv) hvu with hnone | hsome
          · simp [hnone] at hs
          · exact hsome
        have h2_eq : H2 v = some (zu v) := by
          have hs := (hEv_prop H2 h2v).1
          rcases (hEu_prop H2 h2u).2 v (hWall_sub hv) hvu with hnone | hsome
          · simp [hnone] at hs
          · exact hsome
        exact hEv_inj h1v h2v (h1_eq.trans h2_eq.symm)
      -- Disjointify `E` on `W_all` by removing elements shared with any other `u ∈ W_all`
      let E' : ι → Finset (HPlane ι S) := fun v =>
        (E v).filter fun H => ∀ u ∈ W_all, u ≠ v → H ∉ E u
      have hE'_sub : ∀ v ∈ W_all, E' v ⊆ E v := fun v _ => Finset.filter_subset _ _
      have hE'_R : ∀ v ∈ W_all, E' v ⊆ R := fun v hv => by
        obtain ⟨_, hER, _, _, _⟩ := hE_spec v hv
        exact (hE'_sub v hv).trans hER
      have hE'_disj : (W_all : Set ι).PairwiseDisjoint E' := by
        intro v hv u hu hvu
        change Disjoint (E' v) (E' u)
        rw [Finset.disjoint_left]
        intro H hHv hHu
        exact (Finset.mem_filter.mp hHv).2 u hu hvu.symm (hE'_sub u hu hHu)
      have hE_diff : ∀ v ∈ W_all, (E v \ E' v).card ≤ W_all.card := by
        intro v hv
        have hsub : E v \ E' v ⊆ (W_all.erase v).biUnion fun u => E v ∩ E u := by
          intro H hH
          rcases Finset.mem_sdiff.mp hH with ⟨hHv, hnot⟩
          have hnot' : ¬ ∀ u ∈ W_all, u ≠ v → H ∉ E u := fun hall =>
            hnot (Finset.mem_filter.mpr ⟨hHv, hall⟩)
          push Not at hnot'
          obtain ⟨u, huW, huv, hHu⟩ := hnot'
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, huW⟩,
            Finset.mem_inter.mpr ⟨hHv, hHu⟩⟩
        calc (E v \ E' v).card
            ≤ ((W_all.erase v).biUnion fun u => E v ∩ E u).card := Finset.card_le_card hsub
          _ ≤ ∑ u ∈ W_all.erase v, (E v ∩ E u).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ W_all.erase v, 1 := Finset.sum_le_sum fun u hu => by
              rcases Finset.mem_erase.mp hu with ⟨huv, huW⟩
              exact hpair v hv u huW huv.symm
          _ = (W_all.erase v).card := by simp
          _ ≤ W_all.card := Finset.card_le_card (Finset.erase_subset _ _)
      have hsum_E' : ∑ v ∈ W_all, (E' v).card ≤ R.card := by
        rw [← Finset.card_biUnion hE'_disj]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun v hv => hE'_R v hv)
      have hWall_cost : ∑ v ∈ W_all, Fintype.card (S v) ≤
          R.card + V_big.card * (C + K) + V_big.card ^ 2 := by
        have h1 : ∑ v ∈ W_all, Fintype.card (S v) ≤
            ∑ v ∈ W_all, ((E' v).card + (W_all.card + C + K)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨_, _, hcard_v, _, _⟩ := hE_spec v hv
          have hsd := Finset.card_sdiff_add_card_eq_card (hE'_sub v hv)
          have hd := hE_diff v hv
          omega
        have h2 : ∑ v ∈ W_all, ((E' v).card + (W_all.card + C + K)) =
            (∑ v ∈ W_all, (E' v).card) + W_all.card * (W_all.card + C + K) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        have hWle : W_all.card ≤ V_big.card := Finset.card_le_card hWall_sub
        have hmul1 : W_all.card * (C + K) ≤ V_big.card * (C + K) := Nat.mul_le_mul_right _ hWle
        have hmul2 : W_all.card * W_all.card ≤ V_big.card ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hWle hWle
        have hdist : W_all.card * (W_all.card + C + K) =
            W_all.card * W_all.card + W_all.card * (C + K) := by ring
        omega
      -- Assemble final ordered list `ordA := revList ++ U.toList`
      let ordA : List (HPlane ι S) := revList ++ U.toList
      have hR_le_A : R.card ≤ A.card := Finset.card_le_card hRA
      have hU_card : U.card = A.card - R.card := by
        have h1 : U.card + R.card = A.card := Finset.card_sdiff_add_card_eq_card hRA
        omega
      have hord_nod : ordA.Nodup := by
        rw [List.nodup_append]
        refine ⟨hrev_nod, U.nodup_toList, ?_⟩
        intro H1 h1 H2 h2 heq
        subst heq
        have hHR : H1 ∈ R := hrev_fin ▸ List.mem_toFinset.mpr h1
        have hHU : H1 ∈ U := Finset.mem_toList.mp h2
        exact (Finset.mem_sdiff.mp hHU).2 hHR
      have hord_len : ordA.length = A.card := by
        rw [List.length_append, hrev_len, Finset.length_toList, hU_card]
        omega
      have hord_fin : ordA.toFinset = A := by
        ext H
        rw [List.mem_toFinset, List.mem_append]
        constructor
        · rintro (h1 | h2)
          · exact hRA (hrev_fin ▸ List.mem_toFinset.mpr h1)
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1
        · intro hHA
          by_cases hHR : H ∈ R
          · exact Or.inl (List.mem_toFinset.mp (hrev_fin.symm ▸ hHR))
          · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hHA, hHR⟩))
      refine ⟨roundSpecs, R.card, W_all, ordA, hlenK, hRsum, hR_le_A, hspecs, hWall_sub,
        hord_nod, hord_len, hord_fin, ?_⟩
      intro t hsl hord
      have hflat_len : (roundSpecs.flatMap fun p => roundSlots p.1 p.2).length = R.card := by
        rw [List.length_flatMap]
        have : (roundSpecs.map fun p => (roundSlots p.1 p.2).length) = roundSpecs.map roundSize :=
          List.map_congr_left fun p _ => roundSlots_length p.1 p.2
        rw [this, hRsum]
      by_cases hlt : t < R.card
      · dsimp only
        have hlt_flat : t < (roundSpecs.flatMap fun p => roundSlots p.1 p.2).length := by omega
        have hlt_rev : t < revList.length := by omega
        have hsl_eq : (allSlots roundSpecs W_all (A.card - R.card))[t]'hsl =
            (roundSpecs.flatMap fun p => roundSlots p.1 p.2)[t]'hlt_flat := by
          unfold allSlots
          exact List.getElem_append_left hlt_flat
        have hord_t : ordA[t]'hord = revList[t]'hlt_rev := by
          dsimp only [ordA]
          exact List.getElem_append_left hlt_rev
        rw [hsl_eq, hord_t]
        have hinv := hrev_inv t hlt_flat hlt_rev
        exact ⟨hinv.1, fun _ => hinv.2, fun hge => by omega⟩
      · dsimp only
        have hge_flat : (roundSpecs.flatMap fun p => roundSlots p.1 p.2).length ≤ t := by omega
        have hge_rev : revList.length ≤ t := by omega
        have hsl_eq : (allSlots roundSpecs W_all (A.card - R.card))[t]'hsl =
            (W_all, none) := by
          unfold allSlots at hsl ⊢
          rw [List.getElem_append_right hge_flat]
          exact List.getElem_replicate _
        have hord_t : ordA[t]'hord = U.toList[t - R.card]'(by rw [Finset.length_toList]; omega) := by
          dsimp only [ordA]
          rw [List.getElem_append_right hge_rev]
          simp only [hrev_len]
        rw [hsl_eq, hord_t]
        have hmemU : U.toList[t - R.card]'(by rw [Finset.length_toList]; omega) ∈ U :=
          Finset.mem_toList.mp (List.getElem_mem _)
        refine ⟨?_, fun hlt' => by omega, fun _ => hWall_cost⟩
        simp only [slotAllowed]
        exact Finset.subset_biUnion_of_mem (fun H => H.fixed ∩ V_big) hmemU

end ExtractionAndRounds

end Erdos1189BBMST
