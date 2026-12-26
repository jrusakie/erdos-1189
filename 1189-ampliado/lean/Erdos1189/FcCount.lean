import Erdos1189.FcTail

namespace Erdos1189.Fixed
open Finset Grid Shell
open scoped Classical
noncomputable section

namespace Fc

variable {k q b n : ℕ} {U : Mask}

def above (k : ℕ) := k + 9 * cutoff k
def fee (k n : ℕ) := (n+2) * (2^cutoff k + 2*n.choose (above k))
def exception (k : ℕ) (U : Mask) :=
  ((Icc 2 (cutoff k)).powerset.image fun F => U \ F) ∪ endpoints (above k) U

def regular (k q b : ℕ) (U : Mask) :=
  ((Icc 2 b).powersetCard q).biUnion fun F => endpoints k (U \ F)

theorem low_sets (b : ℕ) : (Icc 2 b).powerset.card ≤ 2^b := by
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (Shell.low_card Subset.rfl)

theorem exceptions_le (e : 2*U.card ≤ 3*k) :
    ∑ D ∈ exception k U, charge k D ≤ fee k U.card := by
  have large := Shell.tail_bound (show 2*U.card ≤ 3*(above k) by unfold above; omega)
  have size : (exception k U).card ≤ 2^cutoff k + 2*U.card.choose (above k) :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (low_sets _)) large)
  have bound (D : Mask) (hd : D ∈ exception k U) : charge k D ≤ U.card+2 := by
    have sub : D ⊆ U := by
      rcases mem_union.mp hd with short|long
      · obtain ⟨_,_,rfl⟩ := mem_image.mp short
        exact sdiff_subset
      exact mem_powerset.mp (mem_filter.mp long).1
    exact (Nat.sub_le _ k).trans (Nat.add_le_add_right (card_le_card sub) 2)
  calc
    _ ≤ ∑ _D ∈ exception k U, (U.card+2) := sum_le_sum bound
    _ = (U.card+2) * (exception k U).card := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ size

theorem regular_le (q : ℕ) (s : Icc 2 b ⊆ U) (e : 2*U.card ≤ 3*k) :
    ∑ D ∈ regular k q b U, charge k D ≤ 2^b*(6*(U.card-q).choose k) := by
  let Z := (Icc 2 b).powersetCard q
  have sz : Z.card ≤ 2^b := le_trans (card_le_card (fun _ m =>
    mem_powerset.mpr (mem_powersetCard.mp m).1 : Z ⊆ (Icc 2 b).powerset)) (low_sets _)
  have single (F : Mask) (hF : F ∈ Z) :
      ∑ D ∈ endpoints k (U \ F), charge k D ≤ 6*(U.card-q).choose k := by
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hF
    have he := card_sdiff_of_subset (sub.trans s)
    rw [eq] at he
    rw [← he]
    exact weighted (by omega)
  refine (many_le (charge k) Z (fun F => endpoints k (U \ F))).trans ?_
  refine (sum_le_sum single).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ sz

theorem split (k q b : ℕ) (U : Mask) :
    U.powerset.filter (possible k q b U) ⊆ regular k q b U ∪ exception k U := by
  intro D hd
  obtain ⟨l,u,v⟩ := mem_filter.mp hd
  have t := mem_powerset.mp l
  rcases lt_or_ge (Icc 2 b \ D).card q with c|c
  · apply mem_union_right
    rcases v c with low|high
    · exact mem_union_left _ (mem_image.mpr
        ⟨U \ D,mem_powerset.mpr low,Finset.sdiff_sdiff_eq_self t⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨l,high⟩)
  obtain ⟨F,f⟩ := powersetCard_nonempty.mpr c
  obtain ⟨r,h⟩ := mem_powersetCard.mp f
  have sub : F ⊆ Icc 2 b := r.trans sdiff_subset
  have g : D ⊆ U \ F := fun _ j => mem_sdiff.mpr ⟨t j,fun i => (mem_sdiff.mp (r i)).2 j⟩
  exact mem_union_left _ (mem_biUnion.mpr
    ⟨F,mem_powersetCard.mpr ⟨sub,h⟩,mem_filter.mpr ⟨mem_powerset.mpr g,u⟩⟩)

theorem cost_bound (q : ℕ) (s : Icc 2 b ⊆ U) (e : 2*U.card ≤ 3*k) :
    cap k q b U ≤ 2^b*(6*(U.card-q).choose k) + fee k U.card :=
  (sum_le_sum_of_subset (f:=charge k) (split k q b U)).trans
    ((union_le (charge k) _ _).trans (Nat.add_le_add (regular_le q s e) (exceptions_le e)))

end Fc
end
end Erdos1189.Fixed
