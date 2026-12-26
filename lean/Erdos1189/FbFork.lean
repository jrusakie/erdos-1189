import Erdos1189.FbScales
import Erdos1189.FaLists

/-! Accounting for the exterior and both projected sides without multiplying
the numbers of choices on the two sides. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

private theorem marks_bound {X : Mask} {x : ℕ} (h : X ⊆ Icc 1 x) :
    (allMarks X).card ≤ x^X.card := by
  rw [allMarks_card]
  exact prod_le_pow_card _ _ _ (fun d hd => (mem_Icc.mp (h hd)).2)

private theorem side_rate {k y : ℕ} {D E P : Mask} (hk : 5 ≤ k)
    (hy : 2 ≤ y) (hw : y^66 ≤ width k) (sub : D ⊆ Icc 1 (4*k))
    (se : E ⊆ D) (sp : P ⊆ D) (size : E.card + P.card + threshold k ≤ edge k) :
    (allMarks E).card * (allMarks P).card * y^(k/16) ≤ (4*k)^edge k := by
  obtain ⟨big, yw⟩ := wide_of_power hy hw
  have u := cut_saving big (show k ≤ 4*k by omega) (by omega) (by omega) yw
  refine (Nat.mul_le_mul (Nat.mul_le_mul (marks_bound (se.trans sub))
    (marks_bound (sp.trans sub))) u).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) size

theorem part_rate {k y : ℕ} {D P : Mask} {i : Piece} (hk : 5 ≤ k)
    (hy : 2 ≤ y) (hw : y^66 ≤ width k) (sub : D ⊆ Icc 1 (4*k))
    (size : D.card ≤ edge k) (hp : P ∈ parts k D i) :
    (allMarks (D \ block k D i)).card *
      (1 + (allMarks P).card + (allMarks (block k D i \ P)).card) * y^(k/16) ≤
      3 * (4*k)^edge k := by
  let B := block k D i
  let E := D \ B
  have hb : B ⊆ D := filter_subset _ _
  have he : E ⊆ D := sdiff_subset
  have cp : E.card + B.card = D.card := card_sdiff_add_card_eq_card hb
  obtain ⟨sp, pl, ql⟩ := mem_parts.mp hp
  change threshold k ≤ (B \ P).card at ql
  have cq : (B \ P).card + P.card = B.card := card_sdiff_add_card_eq_card sp
  have a := side_rate hk hy hw sub he (empty_subset D) (by
    rw [card_empty]
    omega)
  rw [allMarks_card ∅, prod_empty, mul_one] at a
  have b := side_rate hk hy hw sub he (sp.trans hb) (by omega)
  have c := side_rate hk hy hw sub he ((show B \ P ⊆ B from sdiff_subset).trans hb) (by omega)
  rw [mul_add,mul_add,mul_one,add_mul,add_mul]
  exact (Nat.add_le_add (Nat.add_le_add a b) c).trans (by omega)

private theorem sum_bound {α : Type} {S : Finset α} {f : α → ℕ} {u z L : ℕ}
    (hs : S.card ≤ L) (hf : ∀ i ∈ S, f i * u ≤ z) :
    (∑ i ∈ S, f i) * u ≤ L * z := by
  rw [sum_mul]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

theorem fork_saving {k y : ℕ} {D : Mask} (hk : 5 ≤ k)
    (hy : 2 ≤ y) (hw : y^66 ≤ width k)
    (sub : D ⊆ Icc 1 (4*k)) (size : D.card ≤ edge k) :
    forkVisits k D * y^(k/16) ≤ 2^(24*k) * (4*k)^edge k := by
  let L := 2^(4*k)
  have hc : D.card ≤ 4*k := (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
  have aux : 4*k+1 ≤ L := Nat.lt_two_pow_self
  have hp : (pieces k D).card ≤ L := card_image_le.trans (hc.trans (by omega))
  have hr (i : Piece) (hi : i ∈ pieces k D) : (range (i.1+1)).card ≤ L := by
    have le := (pieces_le hi).trans (width_le_box hk (wide_of_power hy hw).1)
    rw [card_range]
    exact (Nat.succ_le_succ le).trans aux
  have hx (i : Piece) : (parts k D i).card ≤ L := by
    refine (card_filter_le ..).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((card_filter_le ..).trans hc)
  let r := (4*k)^edge k
  have cost : forkVisits k D * y^(k/16) ≤ L*(L*(L*(3*r))) := by
    unfold forkVisits
    refine sum_bound hp (fun i hi => ?_)
    refine sum_bound (hr i hi) (fun _ _ => ?_)
    exact sum_bound (hx i) fun _ p => part_rate hk hy hw sub size p
  refine cost.trans ?_
  have h3 : 3 ≤ 2^(12*k) :=
    (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  refine Nat.mul_le_mul_right r ((Nat.mul_le_mul_left _ h3).trans ?_)
  unfold L
  rw [← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Erdos1189.Fixed
