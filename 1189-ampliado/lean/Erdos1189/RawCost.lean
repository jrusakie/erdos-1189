import Erdos1189.ClearValue
/-! Count the marked sets themselves. This bound does not require
deduplication of equal records. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

noncomputable section

def arrays (S : Mask) (O : Options) : Family :=
  (S.pi (fun d => O d)).image fun a => assemble S fun d => if h : d ∈ S then a d h else 0

theorem size_arrays (S : Mask) (O : Options) :
    (arrays S O).card ≤ ∏ d ∈ S, (O d).card :=
  card_image_le.trans (card_pi S _).le

theorem in_arrays {O : Options} {r : Choice} (h : ∀ d ∈ S, r d ∈ O d) :
    assemble S r ∈ arrays S O := by
  apply mem_image.mpr
  refine ⟨fun d _ => r d, mem_pi.mpr h,?_⟩
  apply image_congr
  intro i hi
  change i ∈ S at hi
  simp [hi]

theorem instances (p h : ℕ)
    (bound : ∀ S ⊆ U, S.card ≤ K → ∀ B ⊆ U, B.card ≤ E →
      (∏ d ∈ S, (limited c B d).card) * p ≤ h) :
    count c K E U * p ≤ 4^U.card * h := by
  classical
  let L := U.powerset.filter fun S => S.card ≤ K
  let D := U.powerset.filter fun S => S.card ≤ E
  let V := L ×ˢ D
  let f (z : Mask × Mask) := arrays z.1 (limited c z.2)
  have covers : cone c K E ∅ (stock U) ⊆ V.biUnion f := by
    intro P hs
    obtain ⟨sub,_,v⟩ := mem_cone.mp hs
    obtain ⟨S,u,ks,a,reg,e,rfl⟩ := ok_reverse sub v
    let B := paid S c a
    have sb : B ⊆ U := (filter_subset _ _).trans u
    have be : B.card ≤ E := (paid_le _ _ _).trans e
    refine mem_biUnion.mpr ⟨(S,B),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr u,ks⟩,mem_filter.mpr ⟨mem_powerset.mpr sb,be⟩⟩,?_⟩
    refine in_arrays (O:=limited c B) ?_
    intro d hd
    unfold limited
    split
    · exact mem_range.mpr (reg _ hd)
    · rename_i h
      exact mem_filter.mpr ⟨mem_range.mpr (reg _ hd),not_ne_iff.mp
        (fun ne => h (mem_filter.mpr ⟨hd,ne⟩))⟩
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
      exact (Nat.mul_le_mul_right _ (size_arrays z.1 (limited c z.2))).trans
        (bound _ (mem_powerset.mp su) sk _ (mem_powerset.mp bu) be)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ cv

theorem plain (c : Price) (E K : ℕ) (s : U ⊆ Icc 1 x) (t : 0 < x) :
    count c K E U ≤ 4^U.card * x^K := by
  rw [← Nat.mul_one (count _ _ _ _)]
  apply instances
  intro S u sk B _ _
  rw [mul_one]
  apply le_trans _ (Nat.pow_le_pow_right t sk)
  apply prod_le_pow_card
  exact fun d m => (limited_le c B d).trans (mem_Icc.mp (s (u m))).2
end

end Erdos1189.Grid.Stream
