import Erdos1189.Rough
import Mathlib.Data.Fintype.BigOperators

/-! Cardinalities of the actual transfer tables. Repeated records
are counted just once, independently of how the dictionary is stored. -/
namespace Erdos1189.Grid
open Finset
noncomputable section

def images (W : Mask) (c : Price) (S : Mask) (O : Options) : Finset State :=
  (S.pi (fun d => O d)).image fun a => record W c S fun d =>
    if h : d ∈ S then a d h else 0

theorem size_images (W : Mask) (c : Price) (S : Mask) (O : Options) :
    (images W c S O).card ≤ ∏ d ∈ S, (O d).card :=
  card_image_le.trans (card_pi S _).le

theorem in_images {W S : Mask} {c : Price} {O : Options} {a : Choice}
    (h : ∀ d ∈ S, a d ∈ O d) : record W c S a ∈ images W c S O := by
  apply mem_image.mpr
  refine ⟨fun d _ => a d, mem_pi.mpr h,record_congr ?_⟩
  intro i hi
  simp [hi]

def paid (S : Mask) (c : Price) (a : Choice) := S.filter fun d => c d (a d) ≠ 0

theorem paid_le (S : Mask) (c : Price) (a : Choice) : (paid S c a).card ≤ bill c S a := by
  calc
    _ = ∑ _ ∈ paid S c a, 1 := by simp
    _ ≤ ∑ d ∈ paid S c a, c d (a d) :=
      sum_le_sum fun d hd => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hd).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

def limited (c : Price) (B : Mask) : Options := fun d =>
  if d ∈ B then range d else (range d).filter fun a => c d a = 0

theorem entries_bound {W U : Mask} {k e : ℕ} {c : Price} (p h : ℕ)
    (bound : ∀ S ⊆ U, S.card ≤ k → ∀ B ⊆ U, B.card ≤ e →
      (∏ d ∈ S, (limited c B d).card) * p ≤ h) :
    (table W U full c k e).card * p ≤ 4^U.card * h := by
  classical
  let A := U.powerset.filter fun S => S.card ≤ k
  let D := U.powerset.filter fun S => S.card ≤ e
  let V := A ×ˢ D
  let f (z : Mask × Mask) := images W c z.1 (limited c z.2)
  have covers : table W U full c k e ⊆ V.biUnion f := by
    intro s hs
    obtain ⟨⟨ks,es⟩,su,a,reg,he⟩ := mem_table.mp hs
    let B := paid s.1 c a
    have sb : B ⊆ U := (filter_subset _ _).trans su
    have be : B.card ≤ e := (paid_le _ _ _).trans (by rw [he] at es; exact es)
    refine mem_biUnion.mpr ⟨(s.1,B),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr su,ks⟩,mem_filter.mpr ⟨mem_powerset.mpr sb,be⟩⟩,?_⟩
    change s ∈ images W c s.1 (limited c B)
    have ha : ∀ d ∈ s.1, a d ∈ limited c B d := by
      intro d hd
      unfold limited
      split
      · exact reg _ hd
      · rename_i h
        exact mem_filter.mpr ⟨reg _ hd,not_ne_iff.mp
          (fun ne => h (mem_filter.mpr ⟨hd,ne⟩))⟩
    exact he.symm ▸ (in_images (W:=W) (c:=c) ha)
  have cv : V.card ≤ 4^U.card := by
    rw [show (4:ℕ) = 2*2 by decide,mul_pow,← card_powerset]
    unfold V
    rw [card_product]
    exact Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
  calc
    _ ≤ (∑ z ∈ V, (f z).card)*p :=
      Nat.mul_le_mul_right _ ((card_le_card covers).trans card_biUnion_le)
    _ = ∑ z ∈ V, (f z).card*p := sum_mul ..
    _ ≤ ∑ _ ∈ V, h := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hs,hb⟩ := mem_product.mp hz
      obtain ⟨su,sk⟩ := mem_filter.mp hs
      obtain ⟨bu,be⟩ := mem_filter.mp hb
      exact (Nat.mul_le_mul_right _ (size_images W c z.1 (limited c z.2))).trans
        (bound _ (mem_powerset.mp su) sk _ (mem_powerset.mp bu) be)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ cv

end
end Erdos1189.Grid
