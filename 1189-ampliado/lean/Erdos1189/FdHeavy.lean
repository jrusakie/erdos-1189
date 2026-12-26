import Erdos1189.FdRanks
import Erdos1189.FgHigh

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

variable {i j L : ℕ}

/-! A loss of one high-rank level can be paid by the rarity of
top lists. Counting all prefixes with a polynomial loss for every
list would not give the needed comparison. -/

theorem regular_card (a : Icc 2 b ⊆ U) (t : 2*U.card ≤ 3*j) (q : ℕ) :
    (Fc.regular j q b U).card ≤ 2^b * (2*(U.card-q).choose j) := by
  let Z := (Icc 2 b).powersetCard q
  have sz : Z.card ≤ 2^b :=
    (card_le_card (show Z ⊆ (Icc 2 b).powerset from fun _ m =>
      mem_powerset.mpr (mem_powersetCard.mp m).1)).trans (Fc.low_sets _)
  refine (Fj.union_bound (N:=2*(U.card-q).choose j) ?_).trans (Nat.mul_le_mul_right _ sz)
  intro F h
  obtain ⟨s,e⟩ := mem_powersetCard.mp h
  have r := card_sdiff_of_subset (s.trans a)
  rw [e] at r
  rw [←r]
  exact tail_bound (by omega)

theorem regular_mem (s : A ⊆ U) (c : j ≤ A.card)
    (h : q ≤ (Icc 2 b \ A).card) : A ∈ Fc.regular j q b U := by
  obtain ⟨F,f⟩ := powersetCard_nonempty.mpr h
  obtain ⟨r,y⟩ := mem_powersetCard.mp f
  have sub : F ⊆ Icc 2 b := r.trans sdiff_subset
  have g : A ⊆ U \ F := fun _ j => mem_sdiff.mpr ⟨s j,fun i => (mem_sdiff.mp (r i)).2 j⟩
  exact mem_biUnion.mpr
    ⟨F,mem_powersetCard.mpr ⟨sub,y⟩,mem_filter.mpr ⟨mem_powerset.mpr g,c⟩⟩

def specials (k q b : ℕ) := ((fixedRun k).2.filter (scarce q b)).toFinset
def heavy (k j : ℕ) (D : Mask) := (outline k D).filter (fun A => j ≤ A.card)

theorem tail_split (l : 5 ≤ k) (q b j : ℕ) :
    tailSets k j ⊆ Fc.regular j q b (finalStock k) ∪
      (specials k q b).biUnion (heavy k j) := by
  intro A h
  obtain ⟨z,c⟩ := mem_filter.mp h
  obtain ⟨D,m,r⟩ := support_source z
  have u := outline_subset r
  rcases lt_or_ge (Icc 2 b \ D).card q with v|v
  · exact mem_union_right _ (mem_biUnion.mpr ⟨D,Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨m,v⟩),mem_filter.mpr ⟨r,c⟩⟩)
  exact mem_union_left _ (regular_mem (u.trans (fixed_inside l m).1) c
    (v.trans (card_le_card (sdiff_subset_sdiff Subset.rfl u))))

theorem heavy_bound (p : Short q b) (e : b ≤ cutoff k) (l : 5 ≤ k)
    (d : 12+b*(b+1) ≤ k) (t : 3*stock k ≤ 4*k) (s : finalStock k ⊆ Icc 1 (4*k))
    (r : 40 * cutoff k < threshold k) (v : 200 * threshold k < k)
    (h : 3*k ≤ 3*j+threshold k) :
    ((specials k q b).biUnion (heavy k j)).card ≤
      (stock k+2)^6 * (2^cutoff k + 2*(stock k).choose (Fc.above k)) := by
  have a : (specials k q b).card ≤ stock k * Fc.fee k (stock k) :=
    (Multiset.toFinset_card_le _).trans (unusual_bill p e l d t)
  have pay : (stock k * Fc.fee k (stock k)) * (stock k+2)^3 ≤
      (stock k+2)^6 * (2^cutoff k + 2*(stock k).choose (Fc.above k)) := by
    rw [Fc.fee,←mul_assoc,mul_right_comm]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ ((stock k+2) * (stock k+2)) * (stock k+2)^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = (stock k+2)^5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  refine (Fj.union_bound (N:=(stock k+2)^3) ?_).trans ((Nat.mul_le_mul_right _ a).trans pay)
  intro D g
  obtain ⟨m,_⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp g)
  obtain ⟨z,u,_⟩ := fixed_inside l m
  exact outline_high (z.trans s) (card_le_card z) u r v h

end
end Erdos1189.Fixed
