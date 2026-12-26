import Erdos1189.KxPad

/-! Few users of even one small modulus implies a large deficit
on a fixed stable witness. The same exceptional budget works for
all positive integers z, so primality tests are unnecessary here. -/
namespace Erdos1189.Sieved.Exterior
open Finset Filter Grid Shell Fixed
open scoped Classical
noncomputable section

def sparse (k z : ℕ) :=
  (layers (finalStock k) k).filter fun D => (D.filter fun i => z ∣ i).card ≤ z

def small (k : ℕ) := (Icc 1 k).filter fun z => 64*z^2 ≤ k

def exceptional (k : ℕ) := (small k).biUnion (sparse k)

def wide (k : ℕ) := layers (finalStock k) (Fixed.edge k)

variable {k z j : ℕ} {W U : Mask}

private theorem quadruple (r : Room U k) (p : 0 < k)
    (s : 8*(U.card-k) ≤ k) (t : k ≤ j) (d : ℕ) :
    4^d * (level U (j+d)).card ≤ (level U j).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j+(d+1) = j+d+1 from rfl,pow_succ,mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) ih
    apply Nat.le_of_mul_le_mul_left _ p
    rw [mul_left_comm k 4]
    refine (Nat.mul_le_mul_left 4 (down r (by omega : k ≤ j+d))).trans ?_
    rw [←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ s

theorem inserted (sub : W ⊆ finalStock k) (st : Stable W)
    (size : W.card = 2*(z+span k)) (div : ∀ x ∈ W, z ∣ x) :
    (sparse k z).card ≤
    (layers (finalStock k) (Fixed.edge k+(z+span k))).card * 4^(z+span k) := by
  have sel : (sparse k z).image (He.encode W) ⊆
      (layers (finalStock k) (Fixed.edge k+(z+span k))) ×ˢ W.powerset := by
    intro x hx
    obtain ⟨D,m,rfl⟩ := mem_image.mp hx
    obtain ⟨l,c⟩ := mem_filter.mp m
    obtain ⟨a,b,t⟩ := mem_layers.mp l
    refine mem_product.mpr ⟨mem_layers.mpr ⟨union_subset a sub,?_,t.union st⟩,
      mem_powerset.mpr sdiff_subset⟩
    have e : (D ∩ W).card ≤ z := le_trans (card_le_card ?_) c
    · have h := card_union_add_card_inter D W
      change k + span k + (z + span k) ≤ (D ∪ W).card
      omega
    · intro i hi
      obtain ⟨di,wi⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨di,div i wi⟩
  have b := card_le_card sel
  rw [card_image_of_injective _ (He.encode_inj W),card_product,card_powerset,size,pow_mul] at b
  exact b

theorem comparator (r : Room (finalStock k) k) (p : 0 < k)
    (s : 8*((finalStock k).card-k) ≤ k) (d : ℕ) :
    (layers (finalStock k) (Fixed.edge k+d)).card * 4^d ≤ 2 * (wide k).card := by
  have f : k ≤ Fixed.edge k := Nat.le_add_right ..
  have h := layers_size r p (show 4*((finalStock k).card-k) ≤ k by omega)
    (f.trans (Nat.le_add_right _ d))
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [mul_assoc,mul_comm _ (4^d)]
  refine Nat.mul_le_mul_left _ ((quadruple r p s f d).trans (card_le_card ?_))
  intro D hd
  obtain ⟨a,b,c⟩ := mem_level.mp hd
  exact mem_layers.mpr ⟨a,b.ge,c⟩

theorem rare : ∀ᶠ k : ℕ in atTop, (exceptional k).card ≤ k * (2*(wide k).card) := by
  filter_upwards [pad,room_final,Shell.small_deficit 8,eventually_gt_atTop 0] with k h r s p
  have e : (small k).card ≤ k := by
    have g := card_le_card (filter_subset (fun z => 64*z^2 ≤ k) (Icc 1 k))
    rw [Nat.card_Icc] at g
    exact g.trans (by omega)
  calc
    _ ≤ ∑ z ∈ small k, (sparse k z).card := card_biUnion_le
    _ ≤ ∑ _ ∈ small k, 2 * (wide k).card := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨a,b⟩ := mem_filter.mp hz
      obtain ⟨W,i,j,t,u⟩ := h z (mem_Icc.mp a).1 b
      exact (inserted i j t u).trans (comparator r p s.le _)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ e

end
end Erdos1189.Sieved.Exterior
