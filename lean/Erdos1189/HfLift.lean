import Erdos1189.HaData

/-! Move the stable sets to the part of the stock above a fixed bound.
For each power z ≤ K the multiples z(K+1), ..., z(2K) remain available.
The map only changes labels in a fixed set W. -/
namespace Erdos1189.Sieved.Hf
open Finset Grid
open scoped Classical

variable {U W D : Mask} {K p z : ℕ}

def pad (K : ℕ) := K + K*(K+K)

theorem low (K : ℕ) : Icc 2 K ⊆ Icc 2 (pad K) :=
  Icc_subset_Icc_right (Nat.le_add_right _ _)

private theorem users (full : Icc 2 (pad K) ⊆ D) (pr : p.Prime) (a : p ≤ z) (b : z ≤ K) :
    p ≤ ((D \ Icc 2 K).filter (fun i => z ∣ i)).card := by
  have pos := pr.pos.trans_le a
  have lower := pr.two_le
  conv_lhs => rw [← card_range p]
  apply card_le_card_of_injOn (fun i => z*(K+i+1))
  · intro i hi
    change z*(K+i+1) ∈ ((D \ Icc 2 K).filter (fun x => z ∣ x))
    have t := mem_range.mp hi
    have g : K+i+1 ≤ z*(K+i+1) := Nat.le_mul_of_pos_left _ pos
    have top := Nat.mul_le_mul b (show K+i+1 ≤ K+K by omega)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨full (mem_Icc.mpr ⟨by omega,?_⟩),
      fun e => ?_⟩,dvd_mul_right _ _⟩
    · exact top.trans (Nat.le_add_left _ _)
    · have h := (mem_Icc.mp e).2
      omega
  intro i _ l _ eq
  have := Nat.eq_of_mul_eq_mul_left pos eq
  omega

theorem retain (h : Stable D) (v : ∀ i ∈ D, 1 < i) (full : Icc 2 (pad K) ⊆ D) :
    Stable (D \ Icc 2 K) := by
  apply Subset.antisymm _ (Profile.fewer _)
  intro d hd
  refine mem_filter.mpr ⟨hd,fun p hp => ?_⟩
  have m := (mem_sdiff.mp hd).1
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  by_cases small : p ^ d.factorization p ≤ K
  · have g := pr.factorization_pos_of_dvd ne dv
    have le : p ≤ p ^ d.factorization p := by
      simpa only [pow_one] using Nat.pow_le_pow_right pr.pos (show 1 ≤ d.factorization p from g)
    exact users full pr le small
  have peel : d ∈ Profile.peel D := (le_of_eq (show D = Profile.peel D from h)) m
  refine ((mem_filter.mp peel).2 p hp).trans (card_le_card ?_)
  intro i hi
  obtain ⟨mi,di⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mi,fun e => ?_⟩,di⟩
  exact small ((Nat.le_of_dvd (Nat.zero_lt_one.trans (v i mi)) di).trans (mem_Icc.mp e).2)

def project (K : ℕ) (W D : Mask) : Mask × Mask := ((D ∪ W) \ Icc 2 K, W \ D)

theorem recover (s : Icc 2 K ⊆ W) (D : Mask) :
    ((project K W D).1 ∪ W) \ (project K W D).2 = D := by
  ext i
  have : i ∈ Icc 2 K → i ∈ W := fun m => s m
  simp only [project,mem_sdiff,mem_union]
  tauto

theorem project_le (v : ∀ i ∈ U, 1 < i) (st : Stable W)
    (full : Icc 2 (pad K) ⊆ W) (s : W ⊆ U) (j : ℕ) :
    (level U (j+K)).card ≤ 2^W.card * (layers (U \ Icc 2 K) j).card := by
  rw [← card_powerset,mul_comm,← card_product]
  apply card_le_card_of_injOn (project K W)
  · intro D h
    obtain ⟨du,cd,sd⟩ := mem_level.mp h
    have sub := union_subset du s
    have small : Icc 2 K ⊆ D ∪ W := ((low K).trans full).trans subset_union_right
    refine mem_product.mpr ⟨mem_layers.mpr ⟨sdiff_subset_sdiff sub Subset.rfl,?_,
      retain (sd.union st) (fun i e => v i (sub e)) (full.trans subset_union_right)⟩,
      mem_powerset.mpr sdiff_subset⟩
    change j ≤ ((D ∪ W) \ Icc 2 K).card
    rw [card_sdiff_of_subset small,Nat.card_Icc]
    have := card_le_card (show D ⊆ D ∪ W from subset_union_left)
    omega
  intro D _ E _ eq
  have t := congrArg (fun z : Mask × Mask => (z.1 ∪ W) \ z.2) eq
  have u := (low K).trans full
  exact (recover u D).symm.trans (t.trans (recover u E))

end Erdos1189.Sieved.Hf
