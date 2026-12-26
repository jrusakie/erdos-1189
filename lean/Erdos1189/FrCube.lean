import Erdos1189.FrBand
import Erdos1189.FqSafe

/-! All combinations of the allowed marks are reached by the guarded
generator with the zero center. Only small labels can spend quota. -/
namespace Erdos1189.Fixed.Fr
open Finset Grid
open scoped Classical

variable {k : ℕ} {D : Mask} {a : Grid.Choice}

theorem zero_key (k : ℕ) (D : Mask) : (fun _ => 0) ∈ centerKeys k D := by
  let c : Piece → ℕ := fun _ => 0
  have hc : narrow (pieces k D) c ∈ centerKeys k D :=
    narrow_mem fun _ hi => mem_range.mpr (pieces_pos hi)
  have he : narrow (pieces k D) c = c := by
    funext i
    by_cases h : i ∈ pieces k D
    · exact narrow_on c h
    exact Fm.cube_zero hc h
  rw [he] at hc
  exact hc

theorem quota (ha : a ∈ cube D (band k)) (i : Piece) :
    Fm.spent k D (fun _ => 0) a i ≤ 6*width k := by
  have sub : ((block k D i).filter fun d => a d % i.1 ≠ 0) ⊆ Icc 1 (6*width k) := by
    intro d hd
    obtain ⟨hb,nonzero⟩ := mem_filter.mp hd
    obtain ⟨hd,eq⟩ := mem_filter.mp hb
    obtain ⟨low,_,_,guard⟩ := mem_filter.mp (cube_on ha d hd)
    have pos := mem_range.mp low
    refine mem_Icc.mpr ⟨by omega,guard.resolve_right ?_⟩
    rwa [eq]
  exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)

theorem guarded_band (h : 6*width k ≤ 2*(threshold k-1)) :
    cube D (band k) ⊆ safeMarks k D (fun _ => 0) := by
  intro a ha
  rw [mem_safeMarks,mem_valMarks]
  refine ⟨?_,⟨?_,fun i => (quota ha i).trans h⟩,fun _ hd => Fm.cube_zero ha hd⟩
  · intro d hd _ h₂
    exact separated_band (cube_on ha d hd) (cube_on ha _ h₂)
  intro d hd
  exact mem_range.mp (mem_filter.mp (cube_on ha d hd)).1

theorem band_product (h : 6*width k ≤ 2*(threshold k-1)) (v : ∀ d ∈ D, 1 < d) :
    (∏ d ∈ D, d) ≤ (safeMarks k D (fun _ => 0)).card * (12*width k)^D.card := by
  calc
    _ ≤ ∏ d ∈ D, (band k d).card * (12*width k) :=
      prod_le_prod fun d hd => band_card k (v d hd)
    _ = (cube D (band k)).card * (12*width k)^D.card := by
      rw [prod_mul_distrib,prod_const,cube_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (guarded_band h))

end Erdos1189.Fixed.Fr
