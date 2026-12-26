/-
SPDX-License-Identifier: Apache-2.0
Adapted 24 December 2026 for Lean 4.34.1, with narrower imports, file
boundaries and changes to proofs. Source lines 7364--8476 of
Raditya Muhyidin Wijaya, Counting irreducible covering sets by prime extensions,
v1.0, 20 December 2026, https://doi.org/10.5281/zenodo.25438616.
The upper bound is credited in that deposit to @gdyan2022, the PNT component
to PrimeNumberTheoremAnd and @ldy985. The lower bound credits Star Fleet Math
and Wouter van Doorn for the frame. See the accompanying notices.
-/
import Erdos1189.WUpper
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Harmonic.Bounds

/-
# Counting irreducible covering sets
The prime-layer frame and its congruence arguments below are adapted from the local
proof of part (iii), which credits Star Fleet Math (https://www.starfleetmath.com/)
and earlier work of Wouter van Doorn. We defer the freshness condition on the final
period until the frame is closed, so that partial frames can be extended and counted.
-/

namespace Count1189
open Filter Asymptotics
/-- Each newly available modulus forbids at most one extension of a residue. -/
private theorem single_forbidden_extension {p P m : ℕ} (hp : p.Prime)
    (hm : m ∣ P * p) (hn : ¬ m ∣ P) {x a : ℤ} {i j : Fin p}
    (hi : x + (i.val : ℤ) * P ≡ a [ZMOD m])
    (hj : x + (j.val : ℤ) * P ≡ a [ZMOD m]) : i = j := by
  suffices no_lt : ∀ {u v : Fin p}, u < v →
      (x + (u.val : ℤ) * P ≡ a [ZMOD m]) →
      (x + (v.val : ℤ) * P ≡ a [ZMOD m]) → False by
    rcases lt_trichotomy i j with h | h | h
    · exact (no_lt h hi hj).elim
    · exact h
    · exact (no_lt h hj hi).elim
  intro u v huv hu hv
  have huv' : u.val < v.val := huv
  have hpos : 0 < v.val - u.val := by omega
  have hlt : v.val - u.val < p := by omega
  have hcop : p.Coprime (v.val - u.val) :=
    hp.coprime_iff_not_dvd.mpr fun hd => (Nat.not_dvd_of_pos_of_lt hpos hlt) hd
  have hd := Int.modEq_iff_dvd.mp (hu.trans hv.symm)
  have hd' : (m : ℤ) ∣ (((v.val - u.val) * P : ℕ) : ℤ) := by
    convert hd using 1
    rw [Nat.cast_mul, Nat.cast_sub huv'.le]
    ring
  have hnat : m ∣ (v.val - u.val) * P := Int.natCast_dvd_natCast.mp hd'
  have hboth := Nat.dvd_gcd (by simpa only [Nat.mul_comm] using hm : m ∣ p * P) hnat
  rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hboth
  exact hn hboth

/-- Fewer than `p` new congruences leave a free extension to the next period. -/
theorem exists_uncovered_extension {p P : ℕ} (hp : p.Prime) (x : ℤ)
    (F : Finset (ℕ × ℤ)) (hcard : F.card < p)
    (hF : ∀ b ∈ F, b.1 ∣ P * p ∧ ¬ b.1 ∣ P) :
    ∃ j : Fin p, ∀ b ∈ F, ¬ (x + (j.val : ℤ) * P ≡ b.2 [ZMOD b.1]) := by
  classical
  let blocked (b : ℕ × ℤ) : Finset (Fin p) :=
    Finset.univ.filter fun j => x + (j.val : ℤ) * P ≡ b.2 [ZMOD b.1]
  have hs : (F.biUnion blocked).card ≤ F.card := by
    calc
      _ ≤ ∑ b ∈ F, (blocked b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ F, 1 := by
        apply Finset.sum_le_sum
        intro b hb
        rcases hF b hb with ⟨hm, hn⟩
        apply Finset.card_le_one.mpr
        intro i hi j hj
        exact single_forbidden_extension hp hm hn
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      _ = F.card := by simp
  have hd : (F.biUnion blocked).card < (Finset.univ : Finset (Fin p)).card := by
    simpa using hs.trans_lt hcard
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hd
  refine ⟨j, ?_⟩
  intro b hb h
  exact hj (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

private structure Frame where
  length : ℕ
  period : ℕ → ℕ
  radix : ℕ → ℕ
  moduli : ℕ → Finset ℕ
  start : period 0 = 1
  step : ∀ i < length, period (i + 1) = period i * radix i
  prime : ∀ i < length, (radix i).Prime
  card : ∀ i < length, (moduli i).card = radix i - 1
  isNew : ∀ i < length, ∀ m ∈ moduli i, m ∣ period (i + 1) ∧ ¬ m ∣ period i


namespace Frame

variable (F : Frame)

private theorem period_dvd {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.length) :
    F.period i ∣ F.period j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact dvd_rfl
  | succ j ih =>
    by_cases hi : i = j + 1
    · subst i
      exact dvd_rfl
    · have hlt : j < F.length := by omega
      exact (ih (by omega) hlt.le).trans (F.step j hlt ▸ dvd_mul_right _ _)

private theorem period_pos (i : ℕ) (hi : i ≤ F.length) : 0 < F.period i := by
  induction i with
  | zero => simp [F.start]
  | succ i ih =>
    have hlt : i < F.length := by omega
    rw [F.step i hlt]
    exact Nat.mul_pos (ih hlt.le) (F.prime i hlt).pos

private theorem layers_disjoint {i j : ℕ} (hi : i < F.length) (hj : j < F.length)
    (hij : i ≠ j) : Disjoint (F.moduli i) (F.moduli j) := by
  rw [Finset.disjoint_left]
  intro m hmi hmj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (F.isNew j hj m hmj).2 ((F.isNew i hi m hmi).1.trans
      (F.period_dvd (show i + 1 ≤ j by omega) hj.le))
  · exact (F.isNew i hi m hmi).2 ((F.isNew j hj m hmj).1.trans
      (F.period_dvd (show j + 1 ≤ i by omega) hi.le))

private theorem avoids_all_layers (constraints : ℕ → Finset (ℕ × ℤ))
    (hcard : ∀ i < F.length, (constraints i).card < F.radix i)
    (hnew : ∀ i < F.length, ∀ b ∈ constraints i,
      b.1 ∣ F.period (i + 1) ∧ ¬ b.1 ∣ F.period i) :
    ∃ z : ℤ, ∀ i < F.length, ∀ b ∈ constraints i, ¬ z ≡ b.2 [ZMOD b.1] := by
  suffices step : ∀ t ≤ F.length,
      ∃ z : ℤ, ∀ i < t, ∀ b ∈ constraints i, ¬ z ≡ b.2 [ZMOD b.1] from step _ le_rfl
  intro t ht
  induction t with
  | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    have hlt : t < F.length := by omega
    obtain ⟨x, hx⟩ := ih hlt.le
    obtain ⟨j, hj⟩ := exists_uncovered_extension (P := F.period t) (F.prime t hlt) x
      (constraints t) (hcard t hlt) (by simpa only [F.step t hlt] using hnew t hlt)
    refine ⟨x + (j.val : ℤ) * F.period t, ?_⟩
    intro i hi b hb hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · have hd : b.1 ∣ F.period t := (hnew i (h.trans hlt) b hb).1.trans
        (F.period_dvd (show i + 1 ≤ t by omega) hlt.le)
      have hdInt : (b.1 : ℤ) ∣ (F.period t : ℤ) := by exact_mod_cast hd
      have hsame : x ≡ x + (j.val : ℤ) * F.period t [ZMOD b.1] := by
        apply Int.modEq_iff_dvd.mpr
        simpa only [add_sub_cancel_left] using dvd_mul_of_dvd_right hdInt (j.val : ℤ)
      exact hx i h b hb (hsame.trans hc)
    · exact hj b hb hc

private def layerUnion : Finset ℕ := (Finset.range F.length).biUnion F.moduli

private def withAnchor : Finset ℕ := insert (F.period F.length) F.layerUnion

private noncomputable def residue (i : ℕ) (hi : i < F.length) (m : ℕ) (hm : m ∈ F.moduli i) : ℤ :=
  (F.period i : ℤ) * (((Finset.equivFinOfCardEq (F.card i hi) ⟨m, hm⟩).val : ℤ) + 1)

private noncomputable def assignment (m : ℕ) : ℤ := by
  classical
  exact if h : ∃ i < F.length, m ∈ F.moduli i then
    F.residue h.choose h.choose_spec.1 m h.choose_spec.2 else 0

private theorem assignment_of_layer (i : ℕ) (hi : i < F.length) (m : ℕ)
    (hm : m ∈ F.moduli i) : F.assignment m = F.residue i hi m hm := by
  classical
  let h : ∃ j < F.length, m ∈ F.moduli j := ⟨i, hi, hm⟩
  unfold assignment
  rw [dite_eq_left h]
  have heq : h.choose = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (F.layers_disjoint h.choose_spec.1 hi hne)
      h.choose_spec.2 hm
  congr

private theorem assignment_of_anchor (fresh : F.period F.length ∉ F.layerUnion) : F.assignment (F.period F.length) = 0 := by
  classical
  unfold assignment
  exact dite_eq_right (fun ⟨i, hi, hm⟩ => fresh (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hm⟩))

private theorem covers_or_zero (z : ℤ) (t : ℕ) (ht : t ≤ F.length) :
    (∃ m ∈ F.layerUnion, z ≡ F.assignment m [ZMOD m]) ∨ z ≡ 0 [ZMOD F.period t] := by
  induction t with
  | zero => right; simp [F.start, Int.ModEq]
  | succ i ih =>
    have hi : i < F.length := by omega
    rcases ih hi.le with hcovered | hzero
    · exact Or.inl hcovered
    have hdiv : (F.period i : ℤ) ∣ z := by
      simpa only [sub_zero] using Int.modEq_iff_dvd.mp hzero.symm
    obtain ⟨q, hq⟩ := hdiv
    let r := q % (F.radix i : ℤ)
    have hr : z ≡ (F.period i : ℤ) * r [ZMOD F.period (i + 1)] := by
      rw [hq, F.step i hi, Nat.cast_mul]
      exact (Int.mod_modEq q (F.radix i : ℤ)).symm.mul_left'
    by_cases h0 : r = 0
    · right
      simpa [h0] using hr
    · have hp : 0 < (F.radix i : ℤ) := by exact_mod_cast (F.prime i hi).pos
      have hr0 : 0 ≤ r := Int.emod_nonneg q hp.ne'
      have hrp : r < (F.radix i : ℤ) := Int.emod_lt_of_pos q hp
      let j : Fin (F.radix i - 1) := ⟨(r - 1).toNat, by omega⟩
      let e := Finset.equivFinOfCardEq (F.card i hi)
      let m := e.symm j
      refine Or.inl ⟨m.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, m.property⟩, ?_⟩
      rw [F.assignment_of_layer i hi m.val m.property]
      have he : e m = j := e.apply_symm_apply j
      have hj : (j.val : ℤ) + 1 = r := by dsimp [j]; omega
      have ha : F.residue i hi m.val m.property = (F.period i : ℤ) * r := by
        change (F.period i : ℤ) * (((e m).val : ℤ) + 1) = _
        rw [he, hj]
      rw [ha]
      exact hr.of_dvd (by exact_mod_cast (F.isNew i hi m.val m.property).1)

private theorem withAnchor_covers (fresh : F.period F.length ∉ F.layerUnion) (hanchor : 1 < F.period F.length) :
    Erdos1189.IsCoveringSet F.withAnchor := by
  constructor
  · intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hanchor
    · obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hm
      have hn := (F.isNew i (Finset.mem_range.mp hi) m hm).2
      have hd := (F.isNew i (Finset.mem_range.mp hi) m hm).1
      have hpos := F.period_pos (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      by_contra! h
      interval_cases m <;> simp [hpos.ne'] at hd hn
  · refine ⟨F.assignment, fun z => ?_⟩
    rcases F.covers_or_zero z F.length le_rfl with ⟨m, hm, hz⟩ | hz
    · exact ⟨m, Finset.mem_insert_of_mem hm, hz⟩
    · exact ⟨F.period F.length, Finset.mem_insert_self _ _, by rwa [F.assignment_of_anchor fresh]⟩

private theorem new_period {i : ℕ} (hi : i < F.length) : ¬ F.period (i + 1) ∣ F.period i := by
  have hpi := F.period_pos i hi.le
  apply Nat.not_dvd_of_pos_of_lt hpi
  rw [F.step i hi]
  have hmul := Nat.mul_le_mul_left (F.period i) (F.prime i hi).two_le
  omega

/-- A missing class provides enough space to avoid the final anchor as well. -/
private theorem withAnchor_irreducible (fresh : F.period F.length ∉ F.layerUnion) (hanchor : 1 < F.period F.length) :
    Erdos1189.IsIrreducibleCoveringSet F.withAnchor := by
  classical
  refine ⟨F.withAnchor_covers fresh hanchor, ?_⟩
  intro N hN hcover
  obtain ⟨a, ha⟩ := hcover.2
  let raw (i : ℕ) : Finset (ℕ × ℤ) :=
    ((F.moduli i).filter (· ∈ N)).image fun m => (m, a m)
  have hraw (i : ℕ) : (raw i).card ≤ (F.moduli i).card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hraw_new (i : ℕ) (hi : i < F.length) (b : ℕ × ℤ) (hb : b ∈ raw i) :
      b.1 ∣ F.period (i + 1) ∧ ¬ b.1 ∣ F.period i := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
    exact F.isNew i hi m (Finset.mem_filter.mp hm).1
  have hraw_mem (i m : ℕ) (hm : m ∈ F.moduli i) (hn : m ∈ N) : (m, a m) ∈ raw i :=
    Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hn⟩, rfl⟩
  have avoid (z : ℤ) (hz : ∀ i < F.length, ∀ b ∈ raw i, ¬ z ≡ b.2 [ZMOD b.1])
      (hanchorZ : ∀ _ : F.period F.length ∈ N, ¬ z ≡ a (F.period F.length) [ZMOD F.period F.length]) : False := by
    obtain ⟨m, hm, hmz⟩ := ha z
    have hmF : m ∈ F.withAnchor := hN.le hm
    rcases Finset.mem_insert.mp hmF with rfl | hmF
    · exact hanchorZ hm hmz
    · obtain ⟨i, hi, hmF⟩ := Finset.mem_biUnion.mp hmF
      exact hz i (Finset.mem_range.mp hi) (m, a m) (hraw_mem i m hmF hm) hmz
  by_cases hA : F.period F.length ∈ N
  · obtain ⟨m, hm, hmN⟩ := Finset.exists_of_ssubset hN
    have hmF : m ∈ F.layerUnion := by
      rcases Finset.mem_insert.mp hm with rfl | hmF
      · exact (hmN hA).elim
      · exact hmF
    obtain ⟨i, hi0, hmi⟩ := Finset.mem_biUnion.mp hmF
    have hi := Finset.mem_range.mp hi0
    have hlt : (raw i).card < (F.moduli i).card := by
      calc
        _ ≤ ((F.moduli i).filter (· ∈ N)).card := Finset.card_image_le
        _ < (F.moduli i).card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro he
          exact hmN ((Finset.mem_filter.mp (he.symm ▸ hmi)).2)
    let extra : ℕ × ℤ := (F.period (i + 1), a (F.period F.length))
    let all (j : ℕ) := if j = i then insert extra (raw j) else raw j
    have hall_raw (j : ℕ) : raw j ⊆ all j := by
      intro b hb
      by_cases h : j = i
      · subst j
        simp [all, hb]
      · simpa only [all, ite_eq_right h] using hb
    have hc (j : ℕ) (hj : j < F.length) : (all j).card < F.radix j := by
      by_cases h : j = i
      · subst j
        have hbound := Finset.card_insert_le extra (raw i)
        simp only [all, ite_eq_left rfl]
        have hci := F.card i hi
        omega
      · simp only [all, ite_eq_right h]
        have hci := F.card j hj
        have hp := (F.prime j hj).pos
        have hr := hraw j
        omega
    have hnew (j : ℕ) (hj : j < F.length) (b : ℕ × ℤ) (hb : b ∈ all j) :
        b.1 ∣ F.period (j + 1) ∧ ¬ b.1 ∣ F.period j := by
      by_cases h : j = i
      · subst j
        simp only [all, ite_eq_left rfl, Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · exact ⟨dvd_rfl, F.new_period hi⟩
        · exact hraw_new i hi b hb
      · exact hraw_new j hj b (by simpa only [all, ite_eq_right h] using hb)
    obtain ⟨z, hz⟩ := F.avoids_all_layers all hc hnew
    refine avoid z (fun j hj b hb => hz j hj b (hall_raw j hb)) (fun _ hzA => ?_)
    have he : extra ∈ all i := by simp [all]
    exact hz i hi extra he (hzA.of_dvd (by
      exact_mod_cast F.period_dvd (Nat.succ_le_of_lt hi) (le_refl F.length)))
  · have hc (j : ℕ) (hj : j < F.length) : (raw j).card < F.radix j := by
      have hci := F.card j hj
      have hp := (F.prime j hj).pos
      have hr := hraw j
      omega
    obtain ⟨z, hz⟩ := F.avoids_all_layers raw hc hraw_new
    exact avoid z hz (fun h => (hA h).elim)

end Frame

open Finset Erdos1189BBMST
noncomputable section

def Path (P : ℕ) (M : Finset ℕ) : Prop :=
  ∃ F : Frame, F.period F.length = P ∧ F.layerUnion = M

lemma Path.dvd {P : ℕ} {M : Finset ℕ} (h : Path P M) {m : ℕ} (hm : m ∈ M) : m ∣ P := by
  obtain ⟨F, rfl, rfl⟩ := h
  obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hm
  have hi' := mem_range.mp hi
  exact (F.isNew i hi' _ hm).1.trans (F.period_dvd hi' le_rfl)

/-- Expose the frame theorem for final periods with an unused anchor.
Added for the refined finite lower estimate. -/
theorem Path.anchored {P : ℕ} {M : Finset ℕ} (h : Path P M) (u : P ∉ M) (v : 1 < P) :
    Erdos1189.IsIrreducibleCoveringSet (insert P M) := by
  obtain ⟨F,rfl,rfl⟩ := h
  exact F.withAnchor_irreducible u v

lemma Path.step {P p : ℕ} {M S : Finset ℕ} (h : Path P M) (hp : p.Prime)
    (hc : S.card = p - 1) (hs : ∀ d ∈ S, d ∣ P*p ∧ ¬d ∣ P) : Path (P*p) (M ∪ S) := by
  obtain ⟨F, rfl, rfl⟩ := h
  let G : Frame := {
    length := F.length + 1
    period := fun i => if i ≤ F.length then F.period i else F.period F.length*p
    radix := fun i => if i < F.length then F.radix i else p
    moduli := fun i => if i < F.length then F.moduli i else S
    start := by simp [F.start]
    step := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
      · simp only [ite_eq_left hl.le, ite_eq_left hl, ite_eq_left (Nat.succ_le_of_lt hl), F.step i hl]
      · simp
    prime := by
      intro i _
      split
      · exact F.prime i ‹_›
      · exact hp
    card := by
      intro i _
      split
      · exact F.card i ‹_›
      · exact hc
    isNew := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
      · simp only [ite_eq_left hl.le, ite_eq_left hl, ite_eq_left (Nat.succ_le_of_lt hl)]
        exact F.isNew i hl
      · simpa using hs }
  refine ⟨G, by simp [G], ?_⟩
  change (range (F.length + 1)).biUnion _ = _
  rw [range_add_one, biUnion_insert, union_comm]
  congr 1
  · exact biUnion_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  · simp [G]

def Many (P n : ℕ) (x : ℝ) : Prop :=
  ∃ A : Finset (Finset ℕ), Real.exp x ≤ A.card ∧ ∀ M ∈ A, Path P M ∧ M.card = n

lemma Many.step {P p n : ℕ} {x y : ℝ} (h : Many P n x) (hp : p.Prime)
    (C : Finset (Finset ℕ)) (hy : Real.exp y ≤ C.card)
    (hs : ∀ S ∈ C, S.card = p - 1 ∧ ∀ d ∈ S, d ∣ P*p ∧ ¬d ∣ P) :
    Many (P*p) (n + (p-1)) (x+y) := by
  obtain ⟨A, ha, hA⟩ := h
  let f := fun z : Finset ℕ × Finset ℕ => z.1 ∪ z.2
  have recover (z : Finset ℕ × Finset ℕ) (hz : z ∈ A ×ˢ C) :
      ((f z).filter (· ∣ P), (f z).filter (fun d => ¬d ∣ P)) = z := by
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    have hu' := (hA _ hu).1
    have hv' := (hs _ hv).2
    apply Prod.ext
    · ext d
      simp only [f, mem_filter, mem_union]
      exact ⟨fun ⟨a,b⟩ => a.resolve_right (fun h' => (hv' d h').2 b),
        fun a => ⟨.inl a, hu'.dvd a⟩⟩
    · ext d
      simp only [f, mem_filter, mem_union]
      exact ⟨fun ⟨a,b⟩ => a.resolve_left (fun h' => b (hu'.dvd h')),
        fun a => ⟨.inr a, (hv' d a).2⟩⟩
  refine ⟨(A ×ˢ C).image f, ?_, ?_⟩
  · have inj : Set.InjOn f ↑(A ×ˢ C) := by
      intro u hu v hv he
      exact (recover u hu).symm.trans (he ▸ recover v hv : ((f u).filter (· ∣ P),
        (f u).filter (fun d => ¬d ∣ P)) = v)
    rw [card_image_of_injOn inj, card_product, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul ha hy (Real.exp_pos _).le (by positivity)
  · intro M hm
    obtain ⟨⟨a,b⟩, hz, rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨pa,ca⟩ := hA a hu
    obtain ⟨cb,pb⟩ := hs b hv
    have hd : Disjoint a b := disjoint_left.mpr fun d ha' hb => (pb d hb).2 (pa.dvd ha')
    exact ⟨pa.step hp cb pb, (card_union_of_disjoint hd).trans (by rw [ca,cb])⟩

lemma binary (B : ℕ) : Many (2^B) B 0 := by
  induction B with
  | zero =>
    let F : Frame := ⟨0, fun _ => 1, fun _ => 2, fun _ => ∅, rfl, by simp, by simp,
      by simp, by simp⟩
    exact ⟨{∅}, by simp, fun _ hm => by
      rw [mem_singleton.mp hm]
      exact ⟨⟨F, by simp [F], by simp [Frame.layerUnion,F]⟩, rfl⟩⟩
  | succ B ih =>
    have hh : ¬ 2^B * 2 ∣ (2^B : ℕ) :=
      Nat.not_dvd_of_pos_of_lt (by positivity) (by
        have : 0 < (2:ℕ)^B := by positivity
        omega)
    simpa [pow_succ] using ih.step Nat.prime_two {{2^B * 2}} (y := 0) (by simp)
      (by simp [hh])

end


noncomputable section

lemma fresh_count {P p : ℕ} (hP : P ≠ 0) (hp : p.Prime) :
    let H := ((P*p).divisors \ P.divisors).card
    P.divisors.card = (P.factorization p + 1)*H ∧
    (P*p).divisors.card = (P.factorization p + 2)*H := by
  let S := (P*p).primeFactors
  have h := mul_ne_zero hP hp.ne_zero
  have hmem : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left _ _, h⟩
  let a := ∏ q ∈ S.erase p, (P.factorization q + 1)
  have h1 : P.divisors.card = (P.factorization p + 1)*a := by
    rw [Nat.card_divisors hP, show (P.factorization p + 1)*a =
        ∏ q ∈ S, (P.factorization q + 1) from mul_prod_erase S (fun q => P.factorization q + 1) hmem]
    apply prod_subset
    · unfold S
      rw [Nat.primeFactors_mul hP hp.ne_zero]
      exact subset_union_left
    · intro q _ hq
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
      simp [hq]
  have h2 : (P*p).divisors.card = (P.factorization p + 2)*a := by
    rw [Nat.card_divisors h, ← mul_prod_erase S _ hmem]
    congr 1
    · simp [Nat.factorization_mul hP hp.ne_zero, hp.factorization]
    · apply prod_congr rfl
      intro q hq
      simp [Nat.factorization_mul hP hp.ne_zero, hp.factorization,
        (mem_erase.mp hq).1.symm]
  dsimp only
  rw [card_sdiff_of_subset (Nat.divisors_subset_of_dvd h (dvd_mul_right _ _)), h1, h2,
    show (P.factorization p + 2)*a - (P.factorization p + 1)*a = a by
      rw [Nat.succ_mul, Nat.add_sub_cancel_left]]
  exact ⟨rfl,rfl⟩

lemma exp_choose {w H : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hh : 2 * w * Real.exp u ≤ (H : ℝ)) :
    Real.exp ((w : ℝ)*u) ≤ (H.choose w : ℝ) := by
  have hw' : (w : ℝ) ≤ w * Real.exp u := le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr hu)
  have hh' : (w : ℝ) * Real.exp u ≤ ((H + 1 - w : ℕ) : ℝ) := by
    have hwH : w ≤ H := by exact_mod_cast (show (w : ℝ) ≤ H by linarith)
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  rw [Real.exp_nat_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (w.factorial : ℝ) by exact_mod_cast w.factorial_pos)
  calc
    _ ≤ (w : ℝ)^w * (Real.exp u)^w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast w.factorial_le_pow) (by positivity)
    _ ≤ (((H + 1 - w : ℕ) : ℝ))^w := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hh' _
    _ ≤ _ := by
      exact_mod_cast (H.pow_sub_le_descFactorial w).trans_eq
        (Nat.descFactorial_eq_factorial_mul_choose H w)

/-- The exponent envelope v counts how many times each odd prime has been used.
The seed supplies B+1 divisor choices before any of the variable layers. -/
def State (B n : ℕ) (x d : ℝ) (v : ℕ → ℕ) : Prop :=
  ∃ P : ℕ, Many P n x ∧ 4 ≤ P ∧ 2 ∣ P ∧ ¬3 ∣ P ∧
    (∀ q > 3, P.factorization q ≤ v q) ∧
    ((B : ℝ)+1)*Real.exp d ≤ P.divisors.card

lemma start {B : ℕ} (h : 2 ≤ B) : State B B 0 0 (fun _ => 0) := by
  refine ⟨2^B, binary B, Nat.pow_le_pow_right (by decide : 0 < 2) h,
    dvd_pow_self _ (by omega), ?_, ?_, ?_⟩
  · exact fun ha => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ha)
  · intro q hq
    simp [Nat.prime_two.factorization_pow, show 2 ≠ q by omega]
  · simp [Nat.card_divisors (by positivity : (2:ℕ)^B ≠ 0),
      Nat.primeFactors_prime_pow (by omega : B ≠ 0) Nat.prime_two, Nat.prime_two.factorization_pow]

lemma anti (i j : ℕ) (h : i ≤ j) : tauTerm j ≤ tauTerm i := by
  have eq (t : ℕ) : tauTerm t = Real.log (1 + 1 / ((t : ℝ)+1)) := by
    unfold tauTerm
    congr 1
    field_simp
    ring
  rw [eq,eq]
  exact Real.log_le_log (by positivity) (add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)))


lemma State.layer {B n p t : ℕ} {x d u : ℝ} {v : ℕ → ℕ} (s : State B n x d v)
    (hp : p.Prime) (hg : 3 < p) (hv : v p ≤ t)
    (hb : 2*p*(t+1) ≤ B) (hu : 0 ≤ u) (hud : u ≤ d) :
    State B (n+(p-1)) (x+((p-1 : ℕ) : ℝ)*u) (d+tauTerm t)
      (fun q => v q + if p = q then 1 else 0) := by
  obtain ⟨P,hM,hP,h2,h3,hv',hd⟩ := s
  have hP0 : P ≠ 0 := by omega
  have hpp := mul_ne_zero hP0 hp.ne_zero
  let H := (P*p).divisors \ P.divisors
  let e := P.factorization p
  have he : e ≤ t := (hv' p hg).trans hv
  obtain ⟨h1,h2'⟩ := fresh_count hP0 hp
  have hd' : ((B : ℝ)+1)*Real.exp d ≤ ((e : ℝ)+1)*H.card := by
    rw [h1, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hd
    exact hd
  have hmass : 2 * ((p-1 : ℕ) : ℝ) * Real.exp u ≤ H.card := by
    have hnum : 2*(p-1)*(e+1) ≤ B :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (Nat.succ_le_succ he)) hb
    have hcast : 2*((p-1 : ℕ) : ℝ)*(e+1 : ℝ) ≤ B := by exact_mod_cast hnum
    apply le_of_mul_le_mul_left _ (show 0 < (e : ℝ)+1 by positivity)
    rw [← mul_assoc, mul_comm ((e : ℝ)+1)]
    exact (mul_le_mul (hcast.trans (by linarith)) (Real.exp_le_exp.mpr hud)
      (Real.exp_pos _).le (by positivity)).trans hd'
  have hc : Real.exp (((p-1 : ℕ) : ℝ)*u) ≤ (H.powersetCard (p-1)).card := by
    rw [card_powersetCard]
    exact exp_choose hu hmass
  have hS (S : Finset ℕ) (hs : S ∈ H.powersetCard (p-1)) :
      S.card = p - 1 ∧ ∀ m ∈ S, m ∣ P*p ∧ ¬m ∣ P := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    refine ⟨hcard, fun m hm => ?_⟩
    simpa [H, Nat.mem_divisors, hP0, hpp] using hsub hm
  refine ⟨P*p, hM.step hp _ hc hS, hP.trans (Nat.le_mul_of_pos_right _ hp.pos),
    dvd_mul_of_dvd_left h2 _, ?_, ?_, ?_⟩
  · intro ha
    have hdiv := (Nat.prime_three.dvd_mul.mp ha).resolve_left h3
    exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdiv)
  · intro q hq
    rw [Nat.factorization_mul hP0 hp.ne_zero, Finsupp.add_apply, hp.factorization,
      Finsupp.single_apply]
    exact Nat.add_le_add_right (hv' q hq) _
  · rw [Real.exp_add, ← mul_assoc, h2', Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    calc
      _ ≤ (((e : ℝ)+1)*H.card) * Real.exp (tauTerm e) :=
        mul_le_mul hd' (Real.exp_le_exp.mpr (anti e t he)) (Real.exp_pos _).le (by positivity)
      _ = _ := by
        change _ * Real.exp (Real.log (((e : ℝ)+2)/((e : ℝ)+1))) =
          ((e : ℝ)+2)*H.card
        rw [Real.exp_log (by positivity)]
        field_simp

def cost (S : Finset ℕ) := ∑ p ∈ S, (p - 1)

lemma State.cell {B n t : ℕ} {x d u : ℝ} {v : ℕ → ℕ} (s : State B n x d v)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ v p ≤ t ∧ 2*p*(t+1) ≤ B)
    (hu : 0 ≤ u) (hud : u ≤ d) :
    State B (n+cost S) (x+cost S*u) (d+S.card*tauTerm t)
      (fun q => v q + if q ∈ S then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty => simpa [cost] using s
  | @insert p S hnot ih =>
    obtain ⟨hp,hg,hv,hb⟩ := hs p (mem_insert_self _ _)
    have h := (ih fun q hq => hs q (mem_insert_of_mem hq)).layer hp hg
      (show v p + (if p ∈ S then 1 else 0) ≤ t by simpa [hnot] using hv)
      hb hu (hud.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (tauTerm_pos _).le)))
    have heq : (fun q => v q + (if q ∈ S then 1 else 0) + (if p = q then 1 else 0)) =
        fun q => v q + (if q ∈ insert p S then 1 else 0) := by
      funext q
      by_cases hh : p = q
      · subst q; simp [hnot]
      · simp [hh, Ne.symm hh]
    rw [heq] at h
    convert h using 1 <;> simp [cost, sum_insert hnot, card_insert_of_notMem hnot] <;> ring


def FiniteCounts := ∀ k : ℕ,
  {M : Finset ℕ | Erdos1189.IsIrreducibleCoveringSet M ∧ M.card = k}.Finite

lemma State.finish {B n : ℕ} {x d : ℝ} {v : ℕ → ℕ} (s : State B n x d v)
    (hf : FiniteCounts) : Real.exp x ≤ (Erdos1189.irreducibleCount (n+3) : ℝ) := by
  obtain ⟨P,⟨A,ha,hA⟩,hP,h2,h3,_⟩ := s
  let S : Finset ℕ := {3,6}
  have hs : ∀ m ∈ S, m ∣ P*3 ∧ ¬m ∣ P := by
    intro m hm
    simp only [S,mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨dvd_mul_left _ _, h3⟩
    · exact ⟨mul_dvd_mul h2 (dvd_refl 3), fun h => h3 (dvd_trans (by decide : 3 ∣ 6) h)⟩
  let g := fun M : Finset ℕ => insert (P*3) (M ∪ S)
  have hn : ¬ P*3 ∣ P := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have inj : Set.InjOn g ↑A := by
    have recov (M : Finset ℕ) (hm : M ∈ A) : (g M).filter (· ∣ P) = M := by
      ext m
      simp only [g,mem_filter,mem_insert,mem_union]
      exact ⟨fun ⟨hh,hdiv⟩ => (hh.resolve_left (fun he => hn (he ▸ hdiv))).resolve_right
          (fun h => (hs m h).2 hdiv),
        fun h => ⟨.inr (.inl h), (hA M hm).1.dvd h⟩⟩
    intro M hm N hn' he
    rw [← recov M hm, he, recov N hn']
  have sub : (↑(A.image g) : Set (Finset ℕ)) ⊆
      {M | Erdos1189.IsIrreducibleCoveringSet M ∧ M.card = n+3} := by
    intro N hN
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hN
    obtain ⟨pa,ca⟩ := hA _ hm
    have dis : Disjoint M S := disjoint_left.mpr fun m h h' => (hs m h').2 (pa.dvd h)
    have fresh : P*3 ∉ M ∪ S := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hn (pa.dvd h)
      · simp only [S,mem_insert,mem_singleton] at h
        omega
    have cs : S.card = 2 := by decide
    refine ⟨?_, by unfold g; rw [card_insert_of_notMem fresh, card_union_of_disjoint dis, ca, cs]⟩
    obtain ⟨F,hF,hU⟩ := pa.step Nat.prime_three cs hs
    have hirr := F.withAnchor_irreducible (by rwa [hF,hU]) (by rw [hF]; omega)
    simpa only [Frame.withAnchor,hF,hU,g] using hirr
  have hc := Set.ncard_le_ncard sub (hf _)
  rw [Set.ncard_coe_finset, card_image_of_injOn inj] at hc
  exact ha.trans (Nat.cast_le.mpr hc)

end

noncomputable section
def X (k : ℕ) := Real.sqrt (k * Real.log k)
def Y (k : ℕ) := Real.sqrt ((k : ℝ) / Real.log k)
def edge (a : ℝ) (k j t : ℕ) := (j : ℝ) * (a * tauTerm t) * X k
def primes (x : ℝ) := (primesLE ⌊x⌋₊).filter (3 < ·)
def cell (a : ℝ) (k j t : ℕ) := primes (edge a k (j+1) t) \ primes (edge a k j t)
def W (a : ℝ) (k T j : ℕ) := ∑ t ∈ range T, cost (cell a k j t)
def D (a : ℝ) (k T j : ℕ) := ∑ t ∈ range T, ((cell a k j t).card : ℝ)*tauTerm t
def income (a : ℝ) (k T j : ℕ) := ∑ i ∈ range j, D a k T i
def spend (a : ℝ) (k T m : ℕ) := ∑ j ∈ range m, W a k T j
def gain (a : ℝ) (k T m : ℕ) := ∑ j ∈ range m, (W a k T j : ℝ)*income a k T j

variable {a : ℝ} {k j t T m B : ℕ}

lemma edge_mono (ha : 0 < a) {i : ℕ} (h : i ≤ j) :
    edge a k i t ≤ edge a k j t :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (mul_pos ha (tauTerm_pos _)).le) (Real.sqrt_nonneg _)

lemma edge_anti (ha : 0 < a) {r : ℕ} (h : r ≤ t) : edge a k j t ≤ edge a k j r :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (anti r t h) ha.le) (by positivity)) (Real.sqrt_nonneg _)

lemma edge_nn (ha : 0 < a) : 0 ≤ edge a k j t :=
  (show 0 ≤ edge a k 0 t by simp [edge]).trans (edge_mono ha (Nat.zero_le _))

lemma mem_primes {x : ℝ} (hx : 0 ≤ x) {p : ℕ} : p ∈ primes x ↔
    (p : ℝ) ≤ x ∧ p.Prime ∧ 3 < p := by
  simp [primes,primesLE,Nat.le_floor_iff hx,and_assoc]

lemma mem_cell (ha : 0 < a) {p : ℕ} (hp : p ∈ cell a k j t) :
    p.Prime ∧ 3 < p ∧ edge a k j t < p ∧ (p : ℝ) ≤ edge a k (j+1) t := by
  obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨h,p',g⟩ := (mem_primes (edge_nn ha)).mp hu
  exact ⟨p',g,lt_of_not_ge fun h' => hl ((mem_primes (edge_nn ha)).mpr ⟨h',p',g⟩),h⟩

lemma income_nn (a : ℝ) (k T j : ℕ) : 0 ≤ income a k T j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (tauTerm_pos _).le

def Ready (a : ℝ) (k T j t : ℕ) (v : ℕ → ℕ) :=
  ∀ r < T, ∀ p : ℕ, edge a k (if r < t then j+1 else j) r < p → v p ≤ r

lemma block (ha : 0 < a) (hj : j < m)
    (hb : 2 * edge a k m 0 * (T : ℝ) ≤ B)
    {n : ℕ} {x : ℝ} {v : ℕ → ℕ} (s : State B n x (income a k T j) v)
    (hv : Ready a k T j 0 v) (ht : t ≤ T) :
    ∃ w, State B (n+W a k t j) (x+W a k t j*income a k T j)
      (income a k T j+D a k t j) w ∧ Ready a k T j t w := by
  induction t with
  | zero => exact ⟨v,by simpa [W,D] using s,hv⟩
  | succ t ih =>
    obtain ⟨w,h,hw⟩ := ih (by omega)
    have hs (p : ℕ) (hp : p ∈ cell a k j t) :
        p.Prime ∧ 3 < p ∧ w p ≤ t ∧ 2*p*(t+1) ≤ B := by
      obtain ⟨hp',hg,hl,hu⟩ := mem_cell ha hp
      refine ⟨hp',hg,hw t ht p (by simpa using hl),?_⟩
      have hpe : (p : ℝ) ≤ edge a k m 0 :=
        hu.trans ((edge_mono ha hj).trans (edge_anti ha (Nat.zero_le _)))
      have hn := (mul_le_mul (mul_le_mul_of_nonneg_left hpe (by norm_num : (0:ℝ) ≤ 2))
        (show ((t+1 : ℕ) : ℝ) ≤ T by exact_mod_cast ht) (by positivity)
        (mul_nonneg (by norm_num) (edge_nn ha))).trans hb
      exact_mod_cast hn
    have hD : 0 ≤ D a k t j :=
      sum_nonneg fun _ _ => mul_nonneg (by positivity) (tauTerm_pos _).le
    have h' := h.cell _ hs (income_nn a k T j) (le_add_of_nonneg_right hD)
    refine ⟨fun q => w q + if q ∈ cell a k j t then 1 else 0, ?_, ?_⟩
    · simpa only [W,D,Finset.sum_range_succ,Nat.cast_add,add_mul,add_assoc] using h'
    · intro r hr p he
      have hwr : w p ≤ r := by
        apply hw r hr p
        refine lt_of_le_of_lt (edge_mono ha ?_) he
        split_ifs <;> omega
      by_cases hp : p ∈ cell a k j t
      · have ht' := (hs p hp).2.2.1
        have htr : t < r := by
          by_contra! hrt
          rw [ite_eq_left (by omega : r < t+1)] at he
          exact he.not_ge ((mem_cell ha hp).2.2.2.trans (edge_anti ha hrt))
        exact (show w p + (if p ∈ cell a k j t then 1 else 0) ≤ r by rw [ite_eq_left hp]; omega)
      · simpa [hp] using hwr

lemma build (ha : 0 < a) (hB : 2 ≤ B)
    (hb : 2 * edge a k m 0 * (T : ℝ) ≤ B) (hj : j ≤ m) :
    ∃ v, State B (B+spend a k T j) (gain a k T j) (income a k T j) v ∧ Ready a k T j 0 v := by
  induction j with
  | zero => exact ⟨fun _ => 0,by simpa [spend,gain,income] using start hB,fun _ _ _ _ => Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨v,h,hv⟩ := ih (by omega)
    obtain ⟨w,h',hw⟩ := block ha hj hb h hv le_rfl
    refine ⟨w,?_,?_⟩
    · simpa only [spend,gain,income,Finset.sum_range_succ,add_assoc] using h'
    · intro r hr p hp
      exact hw r hr p (by simpa [hr] using hp)

lemma lower (hf : FiniteCounts) (ha : 0 < a)
    (h : (spend a k T m : ℝ) + 5 + 2 * edge a k m 0 * (T : ℝ) ≤ k) :
    0 < (Erdos1189.irreducibleCount k : ℝ) ∧
    gain a k T m ≤ Real.log (Erdos1189.irreducibleCount k) := by
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (edge_nn (k:=k) (j:=m) (t:=0) ha)) (Nat.cast_nonneg (α:=ℝ) T)
  have hc : spend a k T m + 5 ≤ k := by
    exact_mod_cast (show (spend a k T m : ℝ) + 5 ≤ k by linarith)
  let B := k - (spend a k T m + 3)
  have hb : 2 * edge a k m 0 * (T : ℝ) ≤ B := by
    unfold B
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
    linarith
  obtain ⟨_,s,_⟩ := build ha (show 2 ≤ B by unfold B; omega) hb le_rfl
  have h' := s.finish hf
  rw [show B + spend a k T m + 3 = k by unfold B; omega] at h'
  have hp := (Real.exp_pos _).trans_le h'
  exact ⟨hp,(Real.le_log_iff_exp_le hp).mpr h'⟩

end

noncomputable section
open Topology

variable {a : ℝ} {k T m : ℕ}

def PNT := Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
      ((primesLE ⌊x⌋₊).card : ℝ) ≤ (1 + δ) * (x / Real.log x)

lemma pnt_ratio (hp : PNT) :
    Tendsto (fun x : ℝ => (primesLE ⌊x⌋₊).card * Real.log x / x) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hp.1.eventually (lt_mem_nhds hb), eventually_gt_atTop (1:ℝ)] with x hx hx1
    apply lt_of_lt_of_le hx
    apply div_le_div_of_nonneg_right _ (by linarith)
    have he : Chebyshev.theta x = ∑ p ∈ primesLE ⌊x⌋₊, Real.log p := by
      rw [Chebyshev.theta_eq_sum_Icc]
      rfl
    rw [he]
    exact (sum_le_card_nsmul (primesLE ⌊x⌋₊) (fun p => Real.log p) (Real.log x) fun p h => Real.log_le_log
      (by exact_mod_cast (mem_filter.mp h).2.pos)
      ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (mem_Iic.mp (mem_filter.mp h).1))).trans_eq
      (nsmul_eq_mul _ _)
  · intro b hb
    filter_upwards [hp.2 ((b-1)/2) (by linarith), eventually_gt_atTop (1:ℝ)] with x hx hx1
    have hl := Real.log_pos hx1
    calc
      _ ≤ (1 + (b-1)/2) * (x / Real.log x) * Real.log x / x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx hl.le) (by linarith)
      _ = 1 + (b-1)/2 := by field_simp
      _ < _ := by linarith

lemma Xtop : Tendsto X atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

lemma logsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero

lemma invY : Tendsto (fun k => (Y k)⁻¹) atTop (𝓝 0) := by
  simpa [Y,Function.comp_def,← Real.sqrt_inv] using
    (logsmall.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).sqrt

lemma scales {k : ℕ} (hk : 1 < (k : ℝ)) :
    0 < X k ∧ 0 < Y k ∧ X k * Y k = k ∧ X k = Y k * Real.log k := by
  have hl := Real.log_pos hk
  unfold X Y
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [← Real.sqrt_mul (by positivity), show (k:ℝ)*Real.log k*(k/Real.log k) = (k:ℝ)^2
      by field_simp,Real.sqrt_sq (by positivity)]
  · rw [Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt hl.le]

lemma logscale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => Real.log (c * X k) / Real.log k) atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := ht.const_div_atTop (Real.log c)
  have h2 := logsmall.comp ht
  have h := h1.add (((tendsto_const_nhds (x:=(1:ℝ))).add h2).div_const 2)
  rw [show (0:ℝ)+(1+0)/2 = 1/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k hk
  have hl := Real.log_pos hk
  change Real.log c / Real.log k + (1 + Real.log (Real.log k) / Real.log k) / 2 =
    Real.log (c * X k) / Real.log k
  rw [Real.log_mul hc.ne' (scales hk).1.ne', X,
    Real.log_sqrt (by positivity : 0 ≤ (k:ℝ)*Real.log k),
    Real.log_mul (by positivity : (k:ℝ) ≠ 0) hl.ne']
  rw [add_div (Real.log c), div_right_comm _ 2 (Real.log k),
    add_div (Real.log (k:ℝ)), div_self hl.ne']

lemma pi_scale (hp : PNT) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k => ((primes (c*X k)).card : ℝ) / Y k) atTop (𝓝 (2*c)) := by
  rcases hc.eq_or_lt with he|hc
  · subst c
    have h : primes 0 = ∅ := by
      ext p
      simp only [mem_primes le_rfl, notMem_empty, iff_false]
      rintro ⟨h,_,hg⟩
      have : p ≤ 0 := by exact_mod_cast h
      omega
    simp [h]
  have ht : Tendsto (fun k => c * X k) atTop atTop := Tendsto.const_mul_atTop hc Xtop
  have hq := (((pnt_ratio hp).comp ht).div (logscale hc) (by norm_num)).mul_const c
  have hmain : Tendsto (fun k => ((primesLE ⌊c*X k⌋₊).card : ℝ) / Y k)
      atTop (𝓝 (2*c)) := by
    rw [show (1:ℝ)/(1/2)*c = 2*c by ring] at hq
    refine hq.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
        ht.eventually (eventually_gt_atTop (1:ℝ))] with k hk hx
    have hl : 0 < Real.log (c * X k) := Real.log_pos hx
    have hl' := Real.log_pos hk
    obtain ⟨hX,hY,_,hxy⟩ := scales hk
    change (((primesLE ⌊c * X k⌋₊).card : ℝ) * Real.log (c * X k) / (c * X k)) /
        (Real.log (c * X k) / Real.log k) * c = (primesLE ⌊c * X k⌋₊).card / Y k
    field_simp
    rw [hxy]
    ring
  have hdiff : Tendsto (fun k => ((primesLE 3).card : ℝ) * (Y k)⁻¹) atTop (𝓝 0) := by
    simpa using invY.const_mul ((primesLE 3).card : ℝ)
  have h := hmain.sub hdiff
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (3:ℝ))] with k hk
  have h3 : 3 ≤ ⌊c*X k⌋₊ := Nat.le_floor (by simpa using hk)
  have sub : primesLE 3 ⊆ primesLE ⌊c*X k⌋₊ :=
    filter_subset_filter _ (Iic_subset_Iic.mpr h3)
  have eq : primes (c*X k) = primesLE ⌊c*X k⌋₊ \ primesLE 3 := by
    ext p
    simp only [primes,primesLE,mem_filter,Finset.mem_sdiff,mem_Iic]
    grind
  rw [eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sub_div,div_eq_mul_inv _ (Y k)]
  simp only [div_eq_mul_inv]

lemma cells_limit (hp : PNT) (ha : 0 < a) (j t : ℕ) :
    Tendsto (fun k => ((cell a k j t).card : ℝ) / Y k) atTop (𝓝 (2*a*tauTerm t)) := by
  have ht := tauTerm_pos t
  have h := (pi_scale hp (c:=((j+1:ℕ):ℝ)*(a*tauTerm t)) (by positivity)).sub
    (pi_scale hp (c:=(j:ℝ)*(a*tauTerm t)) (by positivity))
  rw [show 2*(((j+1:ℕ):ℝ)*(a*tauTerm t)) - 2*((j:ℝ)*(a*tauTerm t)) =
    2*a*tauTerm t by push_cast; ring] at h
  refine h.congr' ?_
  · filter_upwards with k
    have sub : primes (edge a k j t) ⊆ primes (edge a k (j+1) t) := by
      intro p hh
      obtain ⟨h1,h2,h3⟩ := (mem_primes (edge_nn ha)).mp hh
      exact (mem_primes (edge_nn ha)).mpr ⟨h1.trans (edge_mono ha (by omega)),h2,h3⟩
    rw [cell,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sub_div]
    rfl


def tau (T : ℕ) := ∑ t ∈ range T, tauTerm t ^ 2
def upper (a : ℝ) (k T j : ℕ) :=
  ∑ t ∈ range T, (((j:ℝ)+1)*(a*tauTerm t))*(((cell a k j t).card : ℝ)/Y k)
def lo (a : ℝ) (k T j : ℕ) :=
  ∑ t ∈ range T, ((j:ℝ)*(a*tauTerm t)-(X k)⁻¹)*(((cell a k j t).card : ℝ)/Y k)

lemma w_bounds (ha : 0 < a) (hk : 1 < (k : ℝ)) (T j : ℕ) :
    lo a k T j ≤ (W a k T j : ℝ)/k ∧ (W a k T j : ℝ)/k ≤ upper a k T j := by
  obtain ⟨hX,hY,hxy,_⟩ := scales hk
  have hc (t : ℕ) :
      (edge a k j t - 1) * (cell a k j t).card ≤ (cost (cell a k j t) : ℝ) ∧
      (cost (cell a k j t) : ℝ) ≤ edge a k (j+1) t * (cell a k j t).card := by
    unfold cost
    have const (x : ℝ) : x * (cell a k j t).card = ∑ _p ∈ cell a k j t, x := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [Nat.cast_sum, const, const]
    constructor <;> apply sum_le_sum <;> intro p hp <;>
      obtain ⟨_,hg,hl,hu⟩ := mem_cell ha hp <;>
      rw [Nat.cast_sub (by omega),Nat.cast_one] <;> linarith
  have hk0 : (0:ℝ) < k := by linarith
  unfold W upper lo
  rw [Nat.cast_sum,sum_div]
  constructor
  · apply sum_le_sum
    intro t _
    refine le_trans ?_ (div_le_div_of_nonneg_right (hc t).1 hk0.le)
    unfold edge
    rw [← hxy]
    exact le_of_eq (by field_simp)
  · apply sum_le_sum
    intro t _
    refine (div_le_div_of_nonneg_right (hc t).2 hk0.le).trans ?_
    unfold edge
    rw [← hxy,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by field_simp)

lemma Ulim (hp : PNT) (ha : 0 < a) (T j : ℕ) :
    Tendsto (fun k => upper a k T j) atTop (𝓝 (2*((j:ℝ)+1)*a^2*tau T)) := by
  unfold upper tau
  rw [mul_sum]
  apply tendsto_finsetSum
  intro t _
  convert (cells_limit hp ha j t).const_mul (((j:ℝ)+1)*(a*tauTerm t)) using 2
  ring

lemma Llim (hp : PNT) (ha : 0 < a) (T j : ℕ) :
    Tendsto (fun k => lo a k T j) atTop (𝓝 (2*(j:ℝ)*a^2*tau T)) := by
  unfold lo tau
  rw [mul_sum]
  apply tendsto_finsetSum
  intro t _
  have hz : Tendsto (fun k => (X k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Xtop
  convert ((tendsto_const_nhds (x:=(j:ℝ)*(a*tauTerm t))).sub hz).mul (cells_limit hp ha j t) using 2
  ring

lemma Dlim (hp : PNT) (ha : 0 < a) (T j : ℕ) :
    Tendsto (fun k => D a k T j / Y k) atTop (𝓝 (2*a*tau T)) := by
  simp only [D,tau,sum_div,mul_sum]
  apply tendsto_finsetSum
  intro t _
  simp only [mul_div_right_comm _ (tauTerm t)]
  convert (cells_limit hp ha j t).mul_const (tauTerm t) using 2
  ring

lemma Ilim (hp : PNT) (ha : 0 < a) (T j : ℕ) :
    Tendsto (fun k => income a k T j / Y k) atTop (𝓝 ((j:ℝ)*(2*a*tau T))) := by
  simp only [income,sum_div]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (tendsto_finsetSum (range j) (fun i _ => Dlim hp ha T i))

def total (a : ℝ) (k T m : ℕ) := (∑ j ∈ range m, upper a k T j) +
  5/(k:ℝ) + 2 * (m:ℝ) * (a*tauTerm 0) * T * (Y k)⁻¹
def benefit (a : ℝ) (k T m : ℕ) :=
  ∑ j ∈ range m, lo a k T j * (income a k T j / Y k)
def coeff (a : ℝ) (T m : ℕ) :=
  4*a^3*tau T^2*((m:ℝ)*(m-1:ℝ)*(2*m-1)/6)

lemma total_lim (hp : PNT) (ha : 0 < a) (T m : ℕ) :
    Tendsto (fun k => total a k T m) atTop (𝓝 ((m:ℝ)*(m+1:ℝ)*a^2*tau T)) := by
  have he : (∑ j ∈ range m, 2*((j:ℝ)+1)*a^2*tau T) = (m:ℝ)*(m+1:ℝ)*a^2*tau T := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  have h := ((tendsto_finsetSum (range m) (fun j _ => Ulim hp ha T j)).add
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 5)).add
    (invY.const_mul (2*(m:ℝ)*(a*tauTerm 0)*T))
  simpa only [total,he,mul_zero,add_zero] using h

lemma benefit_lim (hp : PNT) (ha : 0 < a) (T m : ℕ) :
    Tendsto (fun k => benefit a k T m) atTop (𝓝 (coeff a T m)) := by
  have he : (∑ j ∈ range m, 2*(j:ℝ)*a^2*tau T * ((j:ℝ)*(2*a*tau T))) =
      coeff a T m := by
    induction m with
    | zero => simp [coeff]
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold coeff; push_cast; ring
  rw [← he]
  exact tendsto_finsetSum (range m) fun j _ => (Llim hp ha T j).mul (Ilim hp ha T j)


lemma budget (ha : 0 < a) (hk : 1 < (k : ℝ)) (ht : total a k T m < 1) :
    (spend a k T m : ℝ) + 5 + 2 * edge a k m 0 * (T : ℝ) ≤ k := by
  have hk0 : 0 < (k:ℝ) := by linarith
  obtain ⟨_,hY,hxy,_⟩ := scales hk
  have h : (spend a k T m : ℝ) / k ≤ ∑ j ∈ range m, upper a k T j := by
    rw [spend,Nat.cast_sum,sum_div]
    exact sum_le_sum fun j _ => (w_bounds ha hk T j).2
  have he : 2 * edge a k m 0 * (T : ℝ) / k =
      2 * (m:ℝ) * (a*tauTerm 0) * T * (Y k)⁻¹ := by
    unfold edge
    field_simp
    rw [← hxy]
    ring
  apply (div_le_one hk0).mp
  rw [add_div,add_div,he]
  exact (add_le_add (add_le_add h le_rfl) le_rfl).trans ht.le

lemma gain_bound (ha : 0 < a) (hk : 1 < (k : ℝ)) (T m : ℕ) :
    benefit a k T m ≤ gain a k T m / ((k : ℝ) * Y k) := by
  unfold benefit gain
  rw [sum_div]
  apply sum_le_sum
  intro j _
  rw [← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right (w_bounds ha hk T j).1
    (div_nonneg (income_nn _ _ _ _) (scales hk).2.1.le)

def slope (T m : ℕ) := 1 / (((m : ℝ)+1)*Real.sqrt (tau T))

lemma slope_lim (hT : 0 < tau T) :
    Tendsto (fun m => coeff (slope T m) T m) atTop (𝓝 (4*Real.sqrt (tau T)/3)) := by
  have ht : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).sub (ht.const_mul 2)
  have h3 := (tendsto_const_nhds (x:=(2:ℝ))).sub (ht.const_mul 3)
  have h := (((h1.mul h2).mul h3).const_mul (4*Real.sqrt (tau T))).div_const 6
  rw [show 4*Real.sqrt (tau T)*((1-0)*(1-2*0)*(2-3*0))/6 = 4*Real.sqrt (tau T)/3 by ring] at h
  refine h.congr' ?_
  filter_upwards with m
  unfold coeff slope
  have hs := Real.sqrt_pos.mpr hT
  field_simp
  ring_nf
  simp only [show Real.sqrt (tau T) ^ 4 = tau T ^ 2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hT.le]]
  ring

def C := 4*Real.sqrt Erdos1189.bbmstTau/3
def scale (k : ℕ) := (k:ℝ) ^ (3/2 : ℝ) / Real.sqrt (Real.log k)

lemma scale_eq (hk : 1 < (k:ℝ)) : scale k = k * Y k := by
  unfold scale Y
  rw [Real.sqrt_div (by positivity), show (3/2:ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add (by positivity : 0 < (k:ℝ)), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_div_assoc]

lemma below (hf : FiniteCounts) (hp : PNT) {b : ℝ} (hb : b < C) :
    ∀ᶠ k : ℕ in atTop, 0 < (Erdos1189.irreducibleCount k : ℝ) ∧
      b < Real.log (Erdos1189.irreducibleCount k) / scale k := by
  have htau : Tendsto tau atTop (𝓝 Erdos1189.bbmstTau) :=
    bbmstTau_summable.hasSum.tendsto_sum_nat
  have hh : Tendsto (fun T => 4*Real.sqrt (tau T)/3) atTop (𝓝 C) :=
    (htau.sqrt.const_mul 4).div_const 3
  obtain ⟨T,hT,hb'⟩ := ((htau.eventually (lt_mem_nhds bbmstTau_pos)).and
    (hh.eventually (lt_mem_nhds hb))).exists
  obtain ⟨m,hm⟩ := ((slope_lim hT).eventually (lt_mem_nhds hb')).exists
  let a := slope T m
  have ha : 0 < a := by unfold a slope; positivity
  have hcost : (m:ℝ)*(m+1:ℝ)*a^2*tau T < 1 := by
    have hs := Real.sqrt_pos.mpr hT
    unfold a slope
    rw [div_pow,mul_pow,Real.sq_sqrt hT.le]
    field_simp
    nlinarith
  filter_upwards [(total_lim hp ha T m).eventually (gt_mem_nhds hcost),
      (benefit_lim hp ha T m).eventually (lt_mem_nhds hm),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k ht hben hk
  obtain ⟨hpos,hlog⟩ := lower hf ha (budget ha hk ht)
  rw [scale_eq hk]
  exact ⟨hpos, (hben.trans_le (gain_bound ha hk T m)).trans_le
    (div_le_div_of_nonneg_right hlog (mul_nonneg (by positivity) (scales hk).2.1.le))⟩

def UpperBound := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
  (Erdos1189.irreducibleCount k : ℝ) ≤ Real.exp ((C + ε)*scale k)

lemma asymptotic (hf : FiniteCounts) (hp : PNT) (hu : UpperBound) :
    (fun k : ℕ => Real.log (Erdos1189.irreducibleCount k : ℝ)) ~[atTop]
    (fun k => C * scale k) := by
  have hc : 0 < C := by
    have := bbmstTau_pos
    unfold C
    positivity
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < scale k := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k hk
    rw [scale_eq hk]
    exact mul_pos (by positivity) (scales hk).2.1
  have h : Tendsto (fun k : ℕ => Real.log (Erdos1189.irreducibleCount k) / scale k)
      atTop (𝓝 C) := by
    apply tendsto_order.mpr
    constructor
    · exact fun _ hb => (below hf hp hb).mono fun _ h => h.2
    · intro b hb
      filter_upwards [hu ((b-C)/2) (by linarith),below hf hp hc,hpos] with k he hk hs
      have hle := (Real.log_le_log hk.1 he).trans_eq (Real.log_exp _)
      exact ((div_le_iff₀ hs).mpr hle).trans_lt (by linarith)
  apply (isEquivalent_iff_tendsto_one (by
    filter_upwards [hpos] with k hk
    exact (mul_pos hc hk).ne')).mpr
  have hh := h.div_const C
  rw [div_self hc.ne'] at hh
  refine hh.congr' ?_
  filter_upwards with k
  change Real.log (Erdos1189.irreducibleCount k) / scale k / C =
    Real.log (Erdos1189.irreducibleCount k) / (C * scale k)
  ring

end

end Count1189


namespace Count1189
open Filter Erdos1189BBMST

lemma finiteCounts : FiniteCounts := by
  intro k
  refine (Finset.finite_toSet (Finset.Iic (2^(k-1) : ℕ)).powerset).subset ?_
  rintro M ⟨hirr,hcard⟩
  apply Finset.mem_powerset.mpr
  intro m hm
  have hdiv : m ∣ M.lcm id := Finset.dvd_lcm hm
  rw [← hcard]
  exact Finset.mem_Iic.mpr ((Nat.le_of_dvd (simpson_lcm_bound hirr).1 hdiv).trans
    (lcm_le_two_pow hirr))

lemma primeLimit : PNT := by
  refine ⟨?_,fun _ h => primeCounting_upper_pnt h⟩
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne')).mp
    _root_.chebyshev_asymptotic

end Count1189
