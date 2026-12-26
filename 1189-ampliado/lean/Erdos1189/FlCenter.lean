import Erdos1189.FaLists
import Erdos1189.FbRanks

/-! A single center with no exceptions already admits all multiples of
the chosen divisor, independently on each label. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

variable {k d : ℕ} {D : Mask} {c : Piece → ℕ} {e : Piece → Mask}

private theorem multiples_card {p : ℕ} {S : Mask} (hp : 0 < p) (dv : p ∣ d)
    (has : ∀ a < d, a % p = 0 → a ∈ S) : d ≤ S.card * p := by
  have cap : (range (d/p)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun a => a * p)
    · intro a ha
      apply has
      · exact (Nat.mul_lt_mul_of_pos_right (mem_range.mp ha) hp).trans_eq
          (Nat.div_mul_cancel dv)
      exact Nat.mul_mod_left _ _
    intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_right hp eq
  rw [card_range] at cap
  exact (Nat.div_mul_cancel dv).symm.le.trans (Nat.mul_le_mul_right p cap)

private theorem zero_letters (hd : d ∈ D)
    (hc : c (tag k d) = 0) (he : e (tag k d) = ∅) :
    d ≤ (letters k c e d).card * width k := by
  have hi : tag k d ∈ pieces k D := mem_image_of_mem _ hd
  have hb : d ∈ block k D (tag k d) := mem_filter.mpr ⟨hd,rfl⟩
  refine le_trans (multiples_card (pieces_pos hi) (pieces_dvd hb) ?_)
    (Nat.mul_le_mul_left _ (pieces_le hi))
  intro a ha hz
  exact mem_filter.mpr ⟨mem_range.mpr ha,by simp [hz,hc,he]⟩

private theorem batch_billed (hc : c ∈ centerKeys k D) (he : e ∈ errors k D) :
    (batch k D c e).card ≤ centerVisits k D := by
  have b : (batch k D c e).card ≤ ∑ u ∈ errors k D, (batch k D c u).card :=
    single_le_sum (f := fun u => (batch k D c u).card) (fun _ _ => Nat.zero_le _) he
  exact b.trans (single_le_sum
    (f := fun v => ∑ u ∈ errors k D, (batch k D v u).card) (fun _ _ => Nat.zero_le _) hc)

theorem center_lower (k : ℕ) (D : Mask) :
    (∏ d ∈ D, d) ≤ centerVisits k D * (width k)^D.card := by
  let c := narrow (pieces k D) (fun _ => (0 : ℕ))
  let e := narrow (pieces k D) (fun _ => (∅ : Mask))
  have hc : c ∈ centerKeys k D := narrow_mem fun _ hi => mem_range.mpr (pieces_pos hi)
  have he : e ∈ errors k D :=
    narrow_mem fun _ _ => mem_slips.mpr ⟨empty_subset _,by simp⟩
  have large (d : ℕ) (hd : d ∈ D) : d ≤ (letters k c e d).card * width k := by
    have hi : tag k d ∈ pieces k D := mem_image_of_mem _ hd
    exact zero_letters hd (narrow_on _ hi) (narrow_on _ hi)
  calc
    _ ≤ ∏ d ∈ D, (letters k c e d).card * width k := prod_le_prod large
    _ = (batch k D c e).card * (width k)^D.card := by
      rw [prod_mul_distrib,prod_const,batch,cube_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (batch_billed hc he)

end Erdos1189.Fixed
