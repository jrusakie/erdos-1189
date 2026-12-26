/-
SPDX-License-Identifier: Apache-2.0
Adapted 24 December 2026 for Lean 4.34.1, with narrower imports, file
boundaries and changes to proofs. Source lines 2707--3520 of
Raditya Muhyidin Wijaya, Counting irreducible covering sets by prime extensions,
v1.0, 20 December 2026, https://doi.org/10.5281/zenodo.25438616.
The upper bound is credited in that deposit to @gdyan2022, the PNT component
to PrimeNumberTheoremAnd and @ldy985. The lower bound credits Star Fleet Math
and Wouter van Doorn for the frame. See the accompanying notices.
-/
import Erdos1189.Counts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/- Section 2: Normalized Minimal Covering Systems, Simpson's Product Bound, and CRT/Base-p Box Translation. -/

namespace Erdos1189BBMST

open Finset Real Filter
open scoped Classical

section NormalizedAndSimpson

/-- Normalized minimal covering system: finite set of `(m, a)` with `1 < m`, `0 ≤ a < m`,
covering `ℤ` irredundantly. -/
def MinimalSys (A : Finset (ℕ × ℤ)) : Prop :=
  (∀ p ∈ A, 1 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < (p.1 : ℤ)) ∧
  (∀ z : ℤ, ∃ p ∈ A, z ≡ p.2 [ZMOD p.1]) ∧
  (∀ p ∈ A, ∃ z : ℤ, z ≡ p.2 [ZMOD p.1] ∧
    ∀ q ∈ A, q ≠ p → ¬ (z ≡ q.2 [ZMOD q.1]))

/-- Every irreducible covering set `M` is the modulus projection of a normalized minimal covering system
of the same cardinality. -/
lemma normalized_family {M : Finset ℕ} (irr : Erdos1189.IsIrreducibleCoveringSet M) :
    ∃ A : Finset (ℕ × ℤ), MinimalSys A ∧ A.card = M.card ∧ A.image Prod.fst = M := by
  obtain ⟨⟨mods, a, cover⟩, minimal⟩ := irr
  let f : ℕ → ℕ × ℤ := fun m => (m, a m % (m : ℤ))
  have fi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  refine ⟨M.image f, ⟨?_, ?_, ?_⟩, Finset.card_image_of_injective _ fi, ?_⟩
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt (mods m hm)
    exact ⟨mods m hm, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  · intro z
    obtain ⟨m, hm, hcong⟩ := cover z
    exact ⟨f m, Finset.mem_image_of_mem _ hm, hcong.trans (Int.mod_modEq _ _).symm⟩
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    have hmiss : ¬ ∀ z : ℤ, ∃ j ∈ M.erase m, z ≡ a j [ZMOD j] := fun h =>
      minimal _ (Finset.erase_ssubset hm) ⟨fun j hj => mods j (Finset.mem_of_mem_erase hj), a, h⟩
    obtain ⟨z, hz⟩ := Classical.not_forall.mp hmiss
    obtain ⟨j, hj, hcong⟩ := cover z
    have hjm : j = m := by
      by_contra hne
      exact hz ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hcong⟩
    subst hjm
    refine ⟨z, hcong.trans (Int.mod_modEq _ _).symm, ?_⟩
    intro q hq hne hmatch
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact hz ⟨j, Finset.mem_erase.mpr ⟨fun h => hne (congrArg f h), hj⟩,
      hmatch.trans (Int.mod_modEq _ _)⟩
  · ext m
    simp [Finset.image_image, f, Function.comp_def]

/-- An axis-aligned hyperplane (subcube) in `Π i : ι, S i`: `H i = some a` fixes coordinate `i`
to `a`, while `H i = none` leaves coordinate `i` free. -/
abbrev HPlane (ι : Type*) (S : ι → Type*) := (i : ι) → Option (S i)

/-- Point membership in a hyperplane. -/
def HPlane.mem {ι : Type*} {S : ι → Type*} (H : HPlane ι S) (x : (i : ι) → S i) : Prop :=
  ∀ i a, H i = some a → x i = a

/-- The set of coordinates fixed by a hyperplane `H`. -/
def HPlane.fixed {ι : Type*} [Fintype ι] {S : ι → Type*} (H : HPlane ι S) : Finset ι :=
  Finset.univ.filter fun i => (H i).isSome

lemma mem_fixed_iff {ι : Type*} [Fintype ι] {S : ι → Type*} {H : HPlane ι S} {i : ι} :
    i ∈ H.fixed ↔ (H i).isSome := by
  simp [HPlane.fixed]

lemma notMem_fixed_iff {ι : Type*} [Fintype ι] {S : ι → Type*} {H : HPlane ι S} {i : ι} :
    i ∉ H.fixed ↔ H i = none := by
  simp [HPlane.fixed, Option.isSome_iff_ne_none]

/-- Coverage of the slice `{ x | ∀ i ∈ D, x i = z i }` by a family of hyperplanes `A`. -/
def CoversOn {ι : Type*} {S : ι → Type*} (D : Finset ι) (z : (i : ι) → S i)
    (A : Finset (HPlane ι S)) : Prop :=
  ∀ x : (i : ι) → S i, (∀ i ∈ D, x i = z i) → ∃ H ∈ A, H.mem x

/-- Full coverage of `Π i : ι, S i`. -/
def Covers {ι : Type*} {S : ι → Type*} (A : Finset (HPlane ι S)) : Prop :=
  ∀ x : (i : ι) → S i, ∃ H ∈ A, H.mem x

/-- Minimal (irredundant) cover of `Π i : ι, S i`. -/
def IsMinCover {ι : Type*} {S : ι → Type*} (A : Finset (HPlane ι S)) : Prop :=
  Covers A ∧ ∀ H ∈ A, ∃ x : (i : ι) → S i, H.mem x ∧ ∀ H' ∈ A, H' ≠ H → ¬ H'.mem x

lemma coversOn_mono {ι : Type*} {S : ι → Type*} {D : Finset ι} {z : (i : ι) → S i}
    {A B : Finset (HPlane ι S)} (hAB : A ⊆ B) (hA : CoversOn D z A) : CoversOn D z B := by
  intro x hx
  obtain ⟨H, hH, hmem⟩ := hA x hx
  exact ⟨H, hAB hH, hmem⟩

/-- Every covering subfamily `P ∪ C` on a slice contains a minimal `Q ⊆ C` such that `P ∪ Q`
still covers the slice. -/
lemma exists_minimal_subcoverOn {ι : Type*} {S : ι → Type*} [DecidableEq (HPlane ι S)]
    (D : Finset ι) (z : (i : ι) → S i)
    (P C : Finset (HPlane ι S)) (hcov : CoversOn D z (P ∪ C)) :
    ∃ Q ⊆ C, CoversOn D z (P ∪ Q) ∧ ∀ Q' ⊂ Q, ¬ CoversOn D z (P ∪ Q') := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases hmin : ∀ Q' ⊂ C, ¬ CoversOn D z (P ∪ Q')
    · exact ⟨C, Subset.rfl, hcov, hmin⟩
    · push Not at hmin
      obtain ⟨Q', hQ'ss, hQ'cov⟩ := hmin
      have hlt : Q'.card < n := hn ▸ Finset.card_lt_card hQ'ss
      obtain ⟨Q, hQQ', hQcov, hQmin⟩ := ih Q'.card hlt Q' hQ'cov rfl
      exact ⟨Q, hQQ'.trans hQ'ss.subset, hQcov, hQmin⟩

/-- Helper: if `H` is free at `j₀`, then `H.mem (Function.update x j₀ a) ↔ H.mem x`. -/
lemma hplane_mem_update_of_none {ι : Type*} {S : ι → Type*} {H : HPlane ι S}
    {j₀ : ι} (hfree : H j₀ = none) (x : (i : ι) → S i) (a : S j₀) :
    H.mem (Function.update x j₀ a) ↔ H.mem x := by
  constructor <;> intro h i b hib
  · have hne : i ≠ j₀ := by rintro rfl; simp [hfree] at hib
    have := h i b hib
    rwa [Function.update_of_ne hne] at this
  · by_cases hi : i = j₀
    · subst hi; simp [hfree] at hib
    · rw [Function.update_of_ne hi]; exact h i b hib

/-- **Simpson's Relative Bound** (1985 / BBMST Theorem 2.4):
If `F₀ ∪ B` covers the slice `(D, z)`, `F₀` alone does not cover `(D, z)`, every `H ∈ F₀` is free on
`W` (disjoint from `D`), and no coordinate `j ∈ W` can be dropped from `B` while maintaining coverage,
then `1 + ∑ j ∈ W, (|S j| - 1) ≤ B.card`. -/
theorem simpson_relative_bound {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (hS : ∀ i, 2 ≤ Fintype.card (S i)) :
    ∀ (m : ℕ) (D W : Finset ι) (z : (i : ι) → S i)
      (F₀ B : Finset (HPlane ι S)),
      W.card ≤ m →
      Disjoint D W →
      CoversOn D z (F₀ ∪ B) →
      ¬ CoversOn D z F₀ →
      (∀ H ∈ F₀, ∀ j ∈ W, H j = none) →
      (∀ j ∈ W, ¬ CoversOn D z (F₀ ∪ B.filter fun H => H j = none)) →
      1 + ∑ j ∈ W, (Fintype.card (S j) - 1) ≤ B.card := by
  intro m
  induction m with
  | zero =>
    intro D W z F₀ B hWm _ hcov hnotF _ _
    have hW : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hWm)
    subst hW
    simp only [Finset.sum_empty, add_zero]
    by_contra hB0
    have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hBe
    rw [Finset.union_empty] at hcov
    exact hnotF hcov
  | succ m ih =>
    intro D W z F₀ B hWm hDW hcov hnotF hFfree hess
    by_cases hW0 : W = ∅
    · subst hW0
      simp only [Finset.sum_empty, add_zero]
      by_contra hB0
      have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hBe
      rw [Finset.union_empty] at hcov
      exact hnotF hcov
    · obtain ⟨j₀, hj₀W⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      set W' := W.erase j₀
      have hW'card : W'.card ≤ m := by
        have h1 : W'.card = W.card - 1 := Finset.card_erase_of_mem hj₀W
        omega
      have hj₀D : j₀ ∉ D := Finset.disjoint_right.mp hDW hj₀W
      have hDW' : Disjoint (insert j₀ D) W' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase j₀ W, hDW.mono_right (Finset.erase_subset j₀ W)⟩
      set B_free := B.filter fun H => H j₀ = none
      set F₁ := F₀ ∪ B_free
      have hnotF₁ : ¬ CoversOn D z F₁ := hess j₀ hj₀W
      have hF₁free : ∀ H ∈ F₁, H j₀ = none := by
        intro H hH
        rcases Finset.mem_union.mp hH with h0 | hb
        · exact hFfree H h0 j₀ hj₀W
        · exact (Finset.mem_filter.mp hb).2
      have hnotF₁_slice : ∀ a : S j₀, ¬ CoversOn (insert j₀ D) (Function.update z j₀ a) F₁ := by
        intro a hcov_a
        apply hnotF₁
        intro x hx
        have hupd : ∀ i ∈ insert j₀ D, Function.update x j₀ a i = Function.update z j₀ a i := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiD
          · simp
          · have hne : i ≠ j₀ := fun h => hj₀D (h ▸ hiD)
            rw [Function.update_of_ne hne, Function.update_of_ne hne]
            exact hx i hiD
        obtain ⟨H, hH, hmem⟩ := hcov_a (Function.update x j₀ a) hupd
        exact ⟨H, hH, (hplane_mem_update_of_none (hF₁free H hH) x a).mp hmem⟩
      -- Inner induction over a nodup list of values `l : List (S j₀)`
      have hlist : ∀ (l : List (S j₀)), l.Nodup →
          ∀ (P : Finset (HPlane ι S)) (W_done : Finset ι),
            F₀ ⊆ P →
            P ⊆ F₁ →
            W_done ⊆ W' →
            (∀ H ∈ P, ∀ j ∈ W' \ W_done, H j = none) →
            ∃ (Q_all : Finset (HPlane ι S)) (W_new : Finset ι),
              Q_all ⊆ (B_free \ P) ∪ B.filter (fun H => ∃ a ∈ l, H j₀ = some a) ∧
              W_new ⊆ W' \ W_done ∧
              (∀ a ∈ l, CoversOn (insert j₀ D) (Function.update z j₀ a) (P ∪ Q_all)) ∧
              (∀ H ∈ Q_all, ∀ j ∈ (W' \ W_done) \ W_new, H j = none) ∧
              l.length + ∑ j ∈ W_new, (Fintype.card (S j) - 1) ≤ Q_all.card := by
        intro l
        induction l with
        | nil =>
          intro _ P W_done _ _ _ _
          exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _,
            by simp, by simp, by simp⟩
        | cons a l' ihl =>
          intro hnod P W_done hF₀P hPF₁ hWdW' hPfree
          rw [List.nodup_cons] at hnod
          rcases hnod with ⟨ha_not, hnod'⟩
          set B_a := B.filter fun H => H j₀ = some a
          have hcov_a : CoversOn (insert j₀ D) (Function.update z j₀ a) (P ∪ ((B_free \ P) ∪ B_a)) := by
            intro x hx
            have hxD : ∀ i ∈ D, x i = z i := by
              intro i hiD
              have hne : i ≠ j₀ := fun h => hj₀D (h ▸ hiD)
              have := hx i (Finset.mem_insert_of_mem hiD)
              rwa [Function.update_of_ne hne] at this
            have hxj₀ : x j₀ = a := by simpa using hx j₀ (Finset.mem_insert_self j₀ D)
            obtain ⟨H, hH, hmem⟩ := hcov x hxD
            rcases Finset.mem_union.mp hH with hHF₀ | hHB
            · exact ⟨H, Finset.mem_union_left _ (hF₀P hHF₀), hmem⟩
            · by_cases hHP : H ∈ P
              · exact ⟨H, Finset.mem_union_left _ hHP, hmem⟩
              · refine ⟨H, Finset.mem_union_right _ ?_, hmem⟩
                cases hHj : H j₀ with
                | none =>
                  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hHB, hHj⟩, hHP⟩)
                | some b =>
                  have hba : b = a := by
                    have := hmem j₀ b hHj; rw [hxj₀] at this; exact this.symm
                  subst hba
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, hHj⟩)
          obtain ⟨Q_a, hQa_sub, hQa_cov, hQa_min⟩ :=
            exists_minimal_subcoverOn (insert j₀ D) (Function.update z j₀ a) P ((B_free \ P) ∪ B_a) hcov_a
          set W_a := (W' \ W_done).filter fun j => ∃ H ∈ Q_a, (H j).isSome
          have hWa_sub : W_a ⊆ W' \ W_done := Finset.filter_subset _ _
          have hWa_W' : W_a ⊆ W' := hWa_sub.trans Finset.sdiff_subset
          have hQa_bound : 1 + ∑ j ∈ W_a, (Fintype.card (S j) - 1) ≤ Q_a.card := by
            refine ih (insert j₀ D) W_a (Function.update z j₀ a) P Q_a
              ((Finset.card_le_card hWa_W').trans hW'card)
              (hDW'.mono_right hWa_W')
              hQa_cov
              (fun hP => hnotF₁_slice a (coversOn_mono hPF₁ hP))
              (fun H hH j hj => hPfree H hH j (hWa_sub hj))
              ?_
            intro j hj
            have hjsome : ∃ H ∈ Q_a, (H j).isSome := (Finset.mem_filter.mp hj).2
            obtain ⟨H, hHQ, hHj⟩ := hjsome
            have hss : Q_a.filter (fun H => H j = none) ⊂ Q_a := by
              rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
              refine ⟨H, hHQ, ?_⟩
              simp only [Finset.mem_filter, not_and]
              intro _ hnone
              simp [hnone] at hHj
            exact hQa_min _ hss
          -- Apply inner IH to `l'` with `P' = P ∪ (Q_a ∩ B_free)` and `W_done' = W_done ∪ W_a`
          set P' := P ∪ (Q_a ∩ B_free)
          set W_done' := W_done ∪ W_a
          have hF₀P' : F₀ ⊆ P' := hF₀P.trans Finset.subset_union_left
          have hP'F₁ : P' ⊆ F₁ := Finset.union_subset hPF₁
            (Finset.inter_subset_right.trans Finset.subset_union_right)
          have hWd'W' : W_done' ⊆ W' := Finset.union_subset hWdW' hWa_W'
          have hP'free : ∀ H ∈ P', ∀ j ∈ W' \ W_done', H j = none := by
            intro H hH j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjW', hjnot⟩
            have hjnotWd : j ∉ W_done := fun h => hjnot (Finset.mem_union_left _ h)
            have hjnotWa : j ∉ W_a := fun h => hjnot (Finset.mem_union_right _ h)
            rcases Finset.mem_union.mp hH with hHP | hHQB
            · exact hPfree H hHP j (Finset.mem_sdiff.mpr ⟨hjW', hjnotWd⟩)
            · have hHQ : H ∈ Q_a := (Finset.mem_inter.mp hHQB).1
              by_contra hne
              exact hjnotWa (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjW', hjnotWd⟩,
                ⟨H, hHQ, Option.isSome_iff_ne_none.mpr hne⟩⟩)
          obtain ⟨Q_rest, W_rest, hQr_sub, hWr_sub, hQr_cov, hQr_free, hQr_bound⟩ :=
            ihl hnod' P' W_done' hF₀P' hP'F₁ hWd'W' hP'free
          have hdisj_Q : Disjoint Q_a Q_rest := by
            rw [Finset.disjoint_left]
            intro H hHQa hHQr
            have hQr_mem := hQr_sub hHQr
            rcases Finset.mem_union.mp (hQa_sub hHQa) with hHfree | hHBa
            · have hHBf : H ∈ B_free := (Finset.mem_sdiff.mp hHfree).1
              have hHP' : H ∈ P' := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hHQa, hHBf⟩)
              rcases Finset.mem_union.mp hQr_mem with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).2 hHP'
              · obtain ⟨b, _, hHb⟩ := (Finset.mem_filter.mp h2).2
                have hnone := (Finset.mem_filter.mp hHBf).2
                simp [hnone] at hHb
            · have hHa : H j₀ = some a := (Finset.mem_filter.mp hHBa).2
              rcases Finset.mem_union.mp hQr_mem with h1 | h2
              · have hnone := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
                simp [hnone] at hHa
              · obtain ⟨b, hbl', hHb⟩ := (Finset.mem_filter.mp h2).2
                rw [hHa] at hHb
                exact ha_not ((Option.some.inj hHb) ▸ hbl')
          have hdisj_W : Disjoint W_a W_rest := by
            rw [Finset.disjoint_left]
            intro j hjWa hjWr
            exact (Finset.mem_sdiff.mp (hWr_sub hjWr)).2 (Finset.mem_union_right _ hjWa)
          refine ⟨Q_a ∪ Q_rest, W_a ∪ W_rest, ?_, ?_, ?_, ?_, ?_⟩
          · refine Finset.union_subset ?_ ?_
            · refine hQa_sub.trans (Finset.union_subset Finset.subset_union_left ?_)
              intro H hH
              rcases Finset.mem_filter.mp hH with ⟨hHB, hHa⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, a, List.mem_cons_self, hHa⟩)
            · refine hQr_sub.trans (Finset.union_subset ?_ ?_)
              · intro H hH
                rcases Finset.mem_sdiff.mp hH with ⟨hHBf, hHnotP'⟩
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hHBf, fun h => hHnotP' (Finset.mem_union_left _ h)⟩)
              · intro H hH
                rcases Finset.mem_filter.mp hH with ⟨hHB, b, hbl', hHb⟩
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, b, List.mem_cons_of_mem a hbl', hHb⟩)
          · exact Finset.union_subset hWa_sub (hWr_sub.trans (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left))
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hbl'
            · exact coversOn_mono (Finset.union_subset_union_right Finset.subset_union_left) hQa_cov
            · refine coversOn_mono ?_ (hQr_cov b hbl')
              refine Finset.union_subset ?_ (Finset.subset_union_right.trans (Finset.union_subset_union_right Finset.subset_union_right))
              refine Finset.union_subset Finset.subset_union_left ?_
              exact Finset.inter_subset_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
          · intro H hH j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjW, hjnot⟩
            have hjnotWa : j ∉ W_a := fun h => hjnot (Finset.mem_union_left _ h)
            have hjnotWr : j ∉ W_rest := fun h => hjnot (Finset.mem_union_right _ h)
            rcases Finset.mem_union.mp hH with hHQa | hHQr
            · by_contra hne
              exact hjnotWa (Finset.mem_filter.mpr ⟨hjW, ⟨H, hHQa, Option.isSome_iff_ne_none.mpr hne⟩⟩)
            · refine hQr_free H hHQr j (Finset.mem_sdiff.mpr ⟨?_, hjnotWr⟩)
              rcases Finset.mem_sdiff.mp hjW with ⟨hjW', hjnotWd⟩
              exact Finset.mem_sdiff.mpr ⟨hjW', fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hjnotWd h1
                · exact hjnotWa h2⟩
          · rw [List.length_cons, Finset.sum_union hdisj_W, Finset.card_union_of_disjoint hdisj_Q]
            omega
      -- Apply `hlist` to `Finset.univ.toList` of `S j₀`
      let l_all : List (S j₀) := (Finset.univ : Finset (S j₀)).toList
      have hnod_all : l_all.Nodup := Finset.nodup_toList _
      have hlen_all : l_all.length = Fintype.card (S j₀) := by
        simp [l_all]
      obtain ⟨Q_all, W_new, hQ_sub, hW_sub, hQ_cov, hQ_free, hQ_bound⟩ :=
        hlist l_all hnod_all F₀ ∅ Subset.rfl Finset.subset_union_left (Finset.empty_subset _)
          (fun H hH j hj => hFfree H hH j (Finset.erase_subset j₀ W (Finset.mem_sdiff.mp hj).1))
      have hW_eq : W_new = W' := by
        apply Finset.Subset.antisymm
        · exact hW_sub.trans Finset.sdiff_subset
        · intro j hjW'
          by_contra hjnot
          have hjW : j ∈ W := Finset.mem_of_mem_erase hjW'
          apply hess j hjW
          intro x hxD
          have ha_mem : x j₀ ∈ l_all := Finset.mem_toList.mpr (Finset.mem_univ _)
          have hxupd : ∀ i ∈ insert j₀ D, x i = Function.update z j₀ (x j₀) i := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hiD
            · simp
            · have hne : i ≠ j₀ := fun h => hj₀D (h ▸ hiD)
              rw [Function.update_of_ne hne]; exact hxD i hiD
          obtain ⟨H, hH, hmem⟩ := hQ_cov (x j₀) ha_mem x hxupd
          rcases Finset.mem_union.mp hH with hHF₀ | hHQ
          · exact ⟨H, Finset.mem_union_left _ hHF₀, hmem⟩
          · have hHB : H ∈ B := by
              rcases Finset.mem_union.mp (hQ_sub hHQ) with h1 | h2
              · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
              · exact (Finset.mem_filter.mp h2).1
            have hHj : H j = none := hQ_free H hHQ j (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hjW', Finset.notMem_empty _⟩, hjnot⟩)
            exact ⟨H, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, hHj⟩), hmem⟩
      have hQ_sub_B : Q_all ⊆ B := by
        intro H hH
        rcases Finset.mem_union.mp (hQ_sub hH) with h1 | h2
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        · exact (Finset.mem_filter.mp h2).1
      have hcard_Q : Q_all.card ≤ B.card := Finset.card_le_card hQ_sub_B
      rw [hlen_all, hW_eq] at hQ_bound
      have hsum_eq : ∑ j ∈ W, (Fintype.card (S j) - 1) =
          (Fintype.card (S j₀) - 1) + ∑ j ∈ W', (Fintype.card (S j) - 1) :=
        (Finset.add_sum_erase W (fun j => Fintype.card (S j) - 1) hj₀W).symm
      have hSj₀ : 2 ≤ Fintype.card (S j₀) := hS j₀
      omega

/-- **Simpson's Product Bound**: Any minimal hyperplane cover `A` of `Π i : ι, S i` (with `|S i| ≥ 2`)
in which every coordinate `i : ι` is fixed by at least one `H ∈ A` satisfies
`1 + ∑ i, (|S i| - 1) ≤ A.card`. -/
theorem simpson_product_bound {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (hS : ∀ i, 2 ≤ Fintype.card (S i))
    {A : Finset (HPlane ι S)} (hA : IsMinCover A)
    (hact : ∀ i : ι, ∃ H ∈ A, (H i).isSome) :
    1 + ∑ i : ι, (Fintype.card (S i) - 1) ≤ A.card := by
  have hnonempty : Nonempty ((i : ι) → S i) := ⟨fun i =>
    (Fintype.card_pos_iff.mp (by have := hS i; omega : 0 < Fintype.card (S i))).some⟩
  obtain ⟨z⟩ := hnonempty
  refine simpson_relative_bound hS (Fintype.card ι) ∅ Finset.univ z ∅ A
    (by simp) (Finset.disjoint_empty_left _) ?_ ?_ (by simp) ?_
  · intro x _; rw [Finset.empty_union]; exact hA.1 x
  · intro h; obtain ⟨H, hH, _⟩ := h z (by simp); exact Finset.notMem_empty H hH
  · intro j _ hcov
    rw [Finset.empty_union] at hcov
    obtain ⟨H, hHA, hHj⟩ := hact j
    obtain ⟨x, _, hpriv⟩ := hA.2 H hHA
    obtain ⟨H', hH'f, hH'mem⟩ := hcov x (by simp)
    rcases Finset.mem_filter.mp hH'f with ⟨hH'A, hH'j⟩
    have hne : H' ≠ H := by rintro rfl; simp [hH'j] at hHj
    exact hpriv H' hH'A hne hH'mem

end NormalizedAndSimpson

section CRTBoxTranslation

/-- Base-`p` digit expansion identity: `n % p ^ (β + 1) = n % p ^ β + p ^ β * ((n / p ^ β) % p)`. -/
lemma nat_mod_pow_succ (p β n : ℕ) (hp : 0 < p) :
    n % p ^ (β + 1) = n % p ^ β + p ^ β * ((n / p ^ β) % p) := by
  have h1 : n = p ^ (β + 1) * (n / p ^ β / p) + (n % p ^ β + p ^ β * ((n / p ^ β) % p)) := by
    have ha := Nat.div_add_mod n (p ^ β)
    have hb := Nat.div_add_mod (n / p ^ β) p
    calc n = p ^ β * (n / p ^ β) + n % p ^ β := ha.symm
      _ = p ^ β * (p * (n / p ^ β / p) + (n / p ^ β) % p) + n % p ^ β := by rw [hb]
      _ = p ^ (β + 1) * (n / p ^ β / p) + (n % p ^ β + p ^ β * ((n / p ^ β) % p)) := by
        rw [pow_succ]; ring
  have hlt : n % p ^ β + p ^ β * ((n / p ^ β) % p) < p ^ (β + 1) := by
    have h1' : n % p ^ β < p ^ β := Nat.mod_lt n (pow_pos hp β)
    have h2' : (n / p ^ β) % p + 1 ≤ p := Nat.mod_lt _ hp
    calc n % p ^ β + p ^ β * ((n / p ^ β) % p)
        < p ^ β + p ^ β * ((n / p ^ β) % p) := Nat.add_lt_add_right h1' _
      _ = p ^ β * ((n / p ^ β) % p + 1) := by ring
      _ ≤ p ^ β * p := Nat.mul_le_mul_left _ h2'
      _ = p ^ (β + 1) := (pow_succ p β).symm
  conv_lhs => rw [h1]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Congruence modulo `p ^ β` is equivalent to agreement of the first `β` base-`p` digits. -/
lemma nat_modEq_pow_iff_digits {p : ℕ} (hp : 0 < p) (β a b : ℕ) :
    a ≡ b [MOD p ^ β] ↔ ∀ j < β, (a / p ^ j) % p = (b / p ^ j) % p := by
  induction β with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ β ih =>
    constructor
    · intro h j hj
      have hmod : a % p ^ (β + 1) = b % p ^ (β + 1) := h
      rw [nat_mod_pow_succ p β a hp, nat_mod_pow_succ p β b hp] at hmod
      have hrem : a % p ^ β = b % p ^ β := by
        have := congrArg (· % p ^ β) hmod
        simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at this
        exact this
      by_cases hlt : j < β
      · exact ih.mp hrem j hlt
      · have hjeq : j = β := by omega
        subst j
        have hmul : p ^ β * ((a / p ^ β) % p) = p ^ β * ((b / p ^ β) % p) := by omega
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp β) hmul
    · intro h
      have hprev : a % p ^ β = b % p ^ β := ih.mpr fun j hj => h j (by omega)
      have htop : (a / p ^ β) % p = (b / p ^ β) % p := h β (Nat.lt_succ_self β)
      change a % p ^ (β + 1) = b % p ^ (β + 1)
      rw [nat_mod_pow_succ p β a hp, nat_mod_pow_succ p β b hp, hprev, htop]

/-- Reconstructing a number `< p ^ α` from its `α` base-`p` digits. -/
lemma baseP_sum_lt {p : ℕ} (α : ℕ) (d : ℕ → ℕ) (hd : ∀ j < α, d j < p) :
    ∑ j ∈ Finset.range α, d j * p ^ j < p ^ α := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun j hj => hd j (by omega))
    have htop : d α + 1 ≤ p := hd α (Nat.lt_succ_self α)
    calc (∑ j ∈ Finset.range α, d j * p ^ j) + d α * p ^ α
        < p ^ α + d α * p ^ α := Nat.add_lt_add_right hprev _
      _ = (d α + 1) * p ^ α := by ring
      _ ≤ p * p ^ α := Nat.mul_le_mul_right _ htop
      _ = p ^ (α + 1) := by rw [pow_succ']

/-- Extracting the `j`-th base-`p` digit from `∑ i ∈ range α, d i * p ^ i`. -/
lemma baseP_sum_digit {p : ℕ} (hp : 0 < p) (α : ℕ) (d : ℕ → ℕ) (hd : ∀ j < α, d j < p) :
    ∀ j < α, ((∑ i ∈ Finset.range α, d i * p ^ i) / p ^ j) % p = d j := by
  induction α with
  | zero => intro j hj; omega
  | succ α ih =>
    intro j hj
    rw [Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range α, d i * p ^ i
    have hSlt : S < p ^ α := baseP_sum_lt α d (fun i hi => hd i (by omega))
    by_cases hlt : j < α
    · have hdvd : p ^ (j + 1) ∣ p ^ α := Nat.pow_dvd_pow p (by omega)
      have hmod : S + d α * p ^ α ≡ S [MOD p ^ (j + 1)] := by
        change (S + d α * p ^ α) % p ^ (j + 1) = S % p ^ (j + 1)
        rcases hdvd with ⟨c, hc⟩
        rw [hc, show d α * (p ^ (j + 1) * c) = p ^ (j + 1) * (d α * c) by ring, Nat.add_mul_mod_self_left]
      rw [(nat_modEq_pow_iff_digits hp (j + 1) _ _).mp hmod j (Nat.lt_succ_self j)]
      exact ih (fun i hi => hd i (by omega)) j hlt
    · have hjeq : j = α := by omega
      subst j
      have hdiv : (S + d α * p ^ α) / p ^ α = d α := by
        rw [Nat.add_mul_div_right _ _ (pow_pos hp α), Nat.div_eq_of_lt hSlt, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (hd α (Nat.lt_succ_self α))]

/-- Prime-power coordinate set `V(N) = { (p, j) | p ∈ N.primeFactors ∧ j < N.factorization p }`. -/
def primeCoords (N : ℕ) : Finset (ℕ × ℕ) :=
  N.primeFactors.biUnion fun p =>
    (Finset.range (N.factorization p)).image fun j => (p, j)

lemma mem_primeCoords {N : ℕ} {v : ℕ × ℕ} :
    v ∈ primeCoords N ↔ v.1 ∈ N.primeFactors ∧ v.2 < N.factorization v.1 := by
  simp only [primeCoords, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨p, hp, j, hj, rfl⟩
    exact ⟨hp, hj⟩
  · rintro ⟨hp, hj⟩
    exact ⟨v.1, hp, v.2, hj, Prod.eta v⟩

/-- Index type of prime-power coordinates for `N`. -/
abbrev CoordIdx (N : ℕ) := { v : ℕ × ℕ // v ∈ primeCoords N }

/-- Alphabet `Fin p` at coordinate `v = (p, j)`. -/
abbrev CoordVal (N : ℕ) (v : CoordIdx N) := Fin v.1.1

lemma coordVal_card_ge_two {N : ℕ} (v : CoordIdx N) : 2 ≤ Fintype.card (CoordVal N v) := by
  have hp : v.1.1.Prime := Nat.prime_of_mem_primeFactors (mem_primeCoords.mp v.2).1
  simpa using hp.two_le

/-- Map an integer `z : ℤ` to its prime-power base-`p` digits in `Π v : CoordIdx N, Fin v.1.1`. -/
def crtDigitMap (N : ℕ) (z : ℤ) (v : CoordIdx N) : CoordVal N v :=
  let p := v.1.1
  let α := N.factorization p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (mem_primeCoords.mp v.2).1
  ⟨((z % ((p ^ α : ℕ) : ℤ)).toNat / p ^ v.1.2) % p, Nat.mod_lt _ hp.pos⟩

/-- Surjectivity of `crtDigitMap N : ℤ → Π v : CoordIdx N, Fin v.1.1` via CRT. -/
lemma crtDigitMap_surjective {N : ℕ} :
    Function.Surjective (crtDigitMap N) := by
  intro x
  let d : ℕ → ℕ → ℕ := fun p j =>
    if h : (p, j) ∈ primeCoords N then (x ⟨(p, j), h⟩).val else 0
  let b : ℕ → ℕ := fun p => ∑ j ∈ Finset.range (N.factorization p), d p j * p ^ j
  let s : ℕ → ℕ := fun p => p ^ N.factorization p
  have hs : ∀ p ∈ N.primeFactors, s p ≠ 0 := fun p hp =>
    (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
  have hpp : Set.Pairwise (N.primeFactors : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro p hp q hq hne
    change (p ^ N.factorization p).Coprime (q ^ N.factorization q)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _
  let k := (Nat.chineseRemainderOfFinset b s N.primeFactors hs hpp).val
  have hk : ∀ p ∈ N.primeFactors, k ≡ b p [MOD s p] :=
    (Nat.chineseRemainderOfFinset b s N.primeFactors hs hpp).property
  refine ⟨(k : ℤ), funext fun v => Fin.ext ?_⟩
  rcases mem_primeCoords.mp v.2 with ⟨hpN, hjlt⟩
  have hp : v.1.1.Prime := Nat.prime_of_mem_primeFactors hpN
  have hd_lt : ∀ j < N.factorization v.1.1, d v.1.1 j < v.1.1 := by
    intro j hj
    have hvj : (v.1.1, j) ∈ primeCoords N := mem_primeCoords.mpr ⟨hpN, hj⟩
    simp only [d, dite_eq_left hvj]
    exact (x ⟨(v.1.1, j), hvj⟩).isLt
  have hblt : b v.1.1 < s v.1.1 := baseP_sum_lt (N.factorization v.1.1) (d v.1.1) hd_lt
  have hkmod : ((k : ℤ) % ((s v.1.1 : ℕ) : ℤ)).toNat = b v.1.1 := by
    have h1 : (k : ℤ) % ((s v.1.1 : ℕ) : ℤ) = ((k % s v.1.1 : ℕ) : ℤ) := by norm_cast
    rw [h1, Int.toNat_natCast]
    have h2 : k % s v.1.1 = b v.1.1 % s v.1.1 := hk v.1.1 hpN
    rw [h2, Nat.mod_eq_of_lt hblt]
  change (((k : ℤ) % ((s v.1.1 : ℕ) : ℤ)).toNat / v.1.1 ^ v.1.2) % v.1.1 = (x v).val
  rw [hkmod, baseP_sum_digit hp.pos (N.factorization v.1.1) (d v.1.1) hd_lt v.1.2 hjlt]
  have hv_eq : (v.1.1, v.1.2) = v.1 := Prod.eta v.1
  have hmem : (v.1.1, v.1.2) ∈ primeCoords N := by rw [hv_eq]; exact v.2
  simp only [d, dite_eq_left hmem]

/-- If `p ∉ n.primeFactors`, then `n.factorization p = 0`. -/
lemma factorization_eq_zero_of_notMem_primeFactors {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
  exact hp

/-- Arithmetic hyperplane in `Π v : CoordIdx N, Fin v.1.1` corresponding to `z ≡ a [ZMOD m]`. -/
def arithHPlane (N m : ℕ) (a : ℤ) : HPlane (CoordIdx N) (CoordVal N) :=
  fun v => if v.1.2 < m.factorization v.1.1 then some (crtDigitMap N a v) else none

/-- Exact equivalence between modular congruence `z ≡ a [ZMOD m]` (for `m ∣ N`, `0 < m, N`)
and membership in `arithHPlane N m a`. -/
lemma modEq_iff_mem_arithHPlane {N m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmN : m ∣ N) (a z : ℤ) :
    (z ≡ a [ZMOD m]) ↔ (arithHPlane N m a).mem (crtDigitMap N z) := by
  have hm_prod : m = ∏ p ∈ N.primeFactors, p ^ m.factorization p := by
    have h1 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      have := Nat.prod_factorization_pow_eq_self hm0.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using this
    conv_lhs => rw [← h1]
    refine Finset.prod_subset (f := fun p : ℕ => p ^ m.factorization p)
      (Nat.primeFactors_mono hmN hN.ne') ?_
    intro p _ hpnot
    rw [factorization_eq_zero_of_notMem_primeFactors hpnot, pow_zero]
  have hmod_iff_primes : (z ≡ a [ZMOD m]) ↔
      ∀ p ∈ N.primeFactors, z ≡ a [ZMOD ((p ^ m.factorization p : ℕ) : ℤ)] := by
    constructor
    · intro h p _
      have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
      exact h.of_dvd (Int.natCast_dvd_natCast.mpr hdvd)
    · intro h
      rw [Int.modEq_iff_dvd, hm_prod]
      push_cast
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro p hp q hq hne
        change IsCoprime ((p ^ m.factorization p : ℕ) : ℤ) ((q ^ m.factorization q : ℕ) : ℤ)
        have hc : (p ^ m.factorization p).Coprime (q ^ m.factorization q) :=
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _
        exact Nat.isCoprime_iff_coprime.mpr hc
      · intro p hp
        exact Int.modEq_iff_dvd.mp (h p hp)
  rw [hmod_iff_primes]
  -- Now match each prime `p ∈ N.primeFactors` with the base-`p` digits!
  constructor
  · intro h v b hb
    dsimp only [arithHPlane] at hb
    by_cases hjlt : v.1.2 < m.factorization v.1.1
    · rw [ite_eq_left hjlt] at hb
      injection hb with hbeq
      subst hbeq
      rcases mem_primeCoords.mp v.2 with ⟨hpN, _⟩
      have hp : v.1.1.Prime := Nat.prime_of_mem_primeFactors hpN
      have hfac_le : m.factorization v.1.1 ≤ N.factorization v.1.1 :=
        Nat.factorization_le_iff_dvd hm0.ne' hN.ne' |>.mpr hmN v.1.1
      have hcong_p := h v.1.1 hpN
      have hnat_mod : (z % ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ)).toNat ≡
          (a % ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ)).toNat [MOD v.1.1 ^ m.factorization v.1.1] := by
        rw [← Int.natCast_modEq_iff]
        have hposN : (0 : ℤ) < ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ) := by
          exact_mod_cast pow_pos hp.pos _
        rw [Int.toNat_of_nonneg (Int.emod_nonneg z hposN.ne'),
            Int.toNat_of_nonneg (Int.emod_nonneg a hposN.ne')]
        have hdvd : ((v.1.1 ^ m.factorization v.1.1 : ℕ) : ℤ) ∣ ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow v.1.1 hfac_le
        exact ((Int.mod_modEq z _).of_dvd hdvd).trans (hcong_p.trans ((Int.mod_modEq a _).of_dvd hdvd).symm)
      apply Fin.ext
      exact (nat_modEq_pow_iff_digits hp.pos (m.factorization v.1.1) _ _).mp hnat_mod v.1.2 hjlt
    · rw [ite_eq_right hjlt] at hb
      simp at hb
  · intro hmem p hpN
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
    have hfac_le : m.factorization p ≤ N.factorization p :=
      Nat.factorization_le_iff_dvd hm0.ne' hN.ne' |>.mpr hmN p
    have hnat_mod : (z % ((p ^ N.factorization p : ℕ) : ℤ)).toNat ≡
        (a % ((p ^ N.factorization p : ℕ) : ℤ)).toNat [MOD p ^ m.factorization p] := by
      rw [nat_modEq_pow_iff_digits hp.pos]
      intro j hj
      have hv : (p, j) ∈ primeCoords N := mem_primeCoords.mpr ⟨hpN, lt_of_lt_of_le hj hfac_le⟩
      have h1 := hmem ⟨(p, j), hv⟩ (crtDigitMap N a ⟨(p, j), hv⟩) (by simp [arithHPlane, hj])
      exact congrArg Fin.val h1
    rw [← Int.natCast_modEq_iff] at hnat_mod
    have hposN : (0 : ℤ) < ((p ^ N.factorization p : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z hposN.ne'),
        Int.toNat_of_nonneg (Int.emod_nonneg a hposN.ne')] at hnat_mod
    have hdvd : ((p ^ m.factorization p : ℕ) : ℤ) ∣ ((p ^ N.factorization p : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p hfac_le
    exact ((Int.mod_modEq z _).of_dvd hdvd).symm.trans (hnat_mod.trans ((Int.mod_modEq a _).of_dvd hdvd))

/-- Every prime power `p ^ (N.factorization p)` dividing `N = M.lcm id` divides some `m ∈ M`. -/
lemma exists_mem_factorization_eq_lcm {M : Finset ℕ} (hM : ∀ m ∈ M, 0 < m)
    {p : ℕ} (hpN : p ∈ (M.lcm id).primeFactors) :
    ∃ m ∈ M, m.factorization p = (M.lcm id).factorization p := by
  set N := M.lcm id
  have hN0 : N ≠ 0 := by
    intro h0
    simp [h0] at hpN
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
  have hfac_pos : 0 < N.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hN0 (Nat.dvd_of_mem_primeFactors hpN)
  by_contra hall
  push Not at hall
  have hdvd_Np : ∀ m ∈ M, m ∣ N / p := by
    intro m hm
    have hm0 : m ≠ 0 := (hM m hm).ne'
    have hmN : m ∣ N := Finset.dvd_lcm hm
    have hNp0 : N / p ≠ 0 := by
      have hpN_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
      exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hpN_dvd) hp.pos).ne'
    rw [← Nat.factorization_le_iff_dvd hm0 hNp0]
    intro q
    have hleN : m.factorization q ≤ N.factorization q :=
      (Nat.factorization_le_iff_dvd hm0 hN0).mpr hmN q
    have hNp_fac : (N / p).factorization q = N.factorization q - (if q = p then 1 else 0) := by
      have hpN_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
      rw [Nat.factorization_div hpN_dvd]
      simp [Nat.Prime.factorization hp, Finsupp.single_apply, eq_comm]
    rw [hNp_fac]
    by_cases hqp : q = p
    · subst hqp
      have hne := hall m hm
      simp only [↓reduceIte]; omega
    · simp only [hqp, ↓reduceIte, Nat.sub_zero]; exact hleN
  have hN_dvd : N ∣ N / p := Finset.lcm_dvd fun m hm => hdvd_Np m hm
  have hN_le : N ≤ N / p := Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.dvd_of_mem_primeFactors hpN)) hp.pos) hN_dvd
  have hdiv_lt : N / p < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hp.one_lt
  omega

/-- Translating a normalized minimal covering system `A` to a minimal hyperplane cover of `CoordIdx N`. -/
lemma minimalSys_to_minCover {A : Finset (ℕ × ℤ)} (hA : MinimalSys A) :
    let N := (A.image Prod.fst).lcm id
    0 < N ∧
    (∀ p ∈ A, p.1 ∣ N) ∧
    (A.image fun p => arithHPlane N p.1 p.2).card = A.card ∧
    IsMinCover (A.image fun p => arithHPlane N p.1 p.2) ∧
    (∀ v : CoordIdx N, ∃ H ∈ A.image fun p => arithHPlane N p.1 p.2, (H v).isSome) := by
  intro N
  have hNpos : 0 < N := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := Finset.lcm_eq_zero_iff.mp h0
    obtain ⟨m, hm, hm0⟩ := this
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    have := (hA.1 p hp).1
    simp at hm0; omega
  have hdvdN : ∀ p ∈ A, p.1 ∣ N := fun p hp =>
    Finset.dvd_lcm (Finset.mem_image_of_mem Prod.fst hp)
  have hinj : Set.InjOn (fun p : ℕ × ℤ => arithHPlane N p.1 p.2) A := by
    intro p hp q hq heq
    dsimp only at heq
    by_contra hne
    obtain ⟨z, hz1, hz2⟩ := hA.2.2 p hp
    have hmemp : (arithHPlane N p.1 p.2).mem (crtDigitMap N z) :=
      (modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 p hp).1; omega) (hdvdN p hp) p.2 z).mp hz1
    rw [heq] at hmemp
    exact hz2 q hq (fun h => hne h.symm)
      ((modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 q hq).1; omega) (hdvdN q hq) q.2 z).mpr hmemp)
  refine ⟨hNpos, hdvdN, Finset.card_image_of_injOn hinj, ⟨?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := crtDigitMap_surjective x
    obtain ⟨p, hp, hcong⟩ := hA.2.1 z
    exact ⟨arithHPlane N p.1 p.2, Finset.mem_image_of_mem _ hp,
      (modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 p hp).1; omega) (hdvdN p hp) p.2 z).mp hcong⟩
  · intro H hH
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨z, hz1, hz2⟩ := hA.2.2 p hp
    refine ⟨crtDigitMap N z,
      (modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 p hp).1; omega) (hdvdN p hp) p.2 z).mp hz1, ?_⟩
    intro H' hH' hne hmem'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hH'
    have hqp : q ≠ p := fun h => hne (by rw [h])
    exact hz2 q hq hqp
      ((modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 q hq).1; omega) (hdvdN q hq) q.2 z).mpr hmem')
  · intro v
    rcases mem_primeCoords.mp v.2 with ⟨hpN, hjlt⟩
    have hMpos : ∀ m ∈ A.image Prod.fst, 0 < m := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      have := (hA.1 p hp).1; omega
    obtain ⟨m, hm, hmfac⟩ := exists_mem_factorization_eq_lcm hMpos hpN
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    change p.1.factorization v.1.1 = N.factorization v.1.1 at hmfac
    refine ⟨arithHPlane N p.1 p.2, Finset.mem_image_of_mem _ hp, ?_⟩
    simp [arithHPlane, hmfac, hjlt]

/-- Sum of `v.1 - 1` over `primeCoords N` equals `∑ p ∈ N.primeFactors, N.factorization p * (p - 1)`. -/
lemma sum_primeCoords_sub_one (N : ℕ) :
    ∑ v ∈ primeCoords N, (v.1 - 1) = ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) := by
  unfold primeCoords
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp [Finset.sum_const, smul_eq_mul]
  · intro p _ q _ hne
    change Disjoint ((Finset.range (N.factorization p)).image fun j => (p, j))
      ((Finset.range (N.factorization q)).image fun j => (q, j))
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j2, _, h⟩ := Finset.mem_image.mp hv2
    exact hne (Prod.mk.inj h).1.symm

/-- **Simpson's LCM Bound**: For any irreducible covering set `M` with `N = M.lcm id`,
`1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ M.card`. -/
theorem simpson_lcm_bound {M : Finset ℕ} (irr : Erdos1189.IsIrreducibleCoveringSet M) :
    let N := M.lcm id
    0 < N ∧ 1 + ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) ≤ M.card := by
  obtain ⟨A, hA, hcard, himg⟩ := normalized_family irr
  obtain ⟨hNpos, _, hcard_box, hmin_box, hact_box⟩ := minimalSys_to_minCover hA
  rw [himg] at hNpos hcard_box hmin_box hact_box
  have hsb := simpson_product_bound (fun v => coordVal_card_ge_two v) hmin_box hact_box
  rw [hcard_box, hcard] at hsb
  have hsum : ∑ v : CoordIdx (M.lcm id), (Fintype.card (CoordVal (M.lcm id) v) - 1) =
      ∑ v ∈ primeCoords (M.lcm id), (v.1 - 1) := by
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort (primeCoords (M.lcm id)) (fun v => v.1 - 1)
  rw [hsum, sum_primeCoords_sub_one] at hsb
  exact ⟨hNpos, hsb⟩

/-- Elementary inequality: `p ≤ 2 ^ (p - 1)` for all `p ≥ 1`. -/
lemma le_two_pow_sub_one {p : ℕ} (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 := ih (by omega)
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [pow_succ']
      omega

/-- Corollary: For any irreducible covering set `M`, `M.lcm id ≤ 2 ^ (M.card - 1)`. -/
theorem lcm_le_two_pow {M : Finset ℕ} (irr : Erdos1189.IsIrreducibleCoveringSet M) :
    M.lcm id ≤ 2 ^ (M.card - 1) := by
  obtain ⟨hNpos, hsb⟩ := simpson_lcm_bound irr
  set N := M.lcm id
  have hN_eq : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hNpos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using this.symm
  calc N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := hN_eq
    _ ≤ ∏ p ∈ N.primeFactors, (2 ^ (p - 1)) ^ N.factorization p := by
        refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left
          (le_two_pow_sub_one (Nat.prime_of_mem_primeFactors hp).one_le) _
    _ = ∏ p ∈ N.primeFactors, 2 ^ (N.factorization p * (p - 1)) := by
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
    _ = 2 ^ (∑ p ∈ N.primeFactors, N.factorization p * (p - 1)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ (M.card - 1) := Nat.pow_le_pow_right (by omega) (by omega)

end CRTBoxTranslation

end Erdos1189BBMST
