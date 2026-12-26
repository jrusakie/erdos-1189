import Erdos1189.OneCover
import Erdos1189.AllPools

/-! Accounting for the support-free rule. Count distinct exterior
summaries, each with its local summaries on *every* possible subpool.
Entries at smaller budgets or shorter prefixes are included. -/
namespace Erdos1189.Grid.Scalar
open Finset Filter
noncomputable section
variable {W U V Y H : Mask} {c : Price} {k K i e : ℕ} {j : Cut} {v : Bool}

theorem dp_sub (s : V ⊆ U) (l : i ≤ k) :
    dp W V c i e ⊆ dp W U c k e := by
  rw [dp_eq,dp_eq]
  apply image_mono
  intro t m
  obtain ⟨⟨a,b⟩,r,p⟩ := mem_table.mp m
  exact mem_table.mpr ⟨⟨a.trans l,b⟩,r.trans s,p⟩

def ext (W U : Mask) (K : ℕ) (j : Cut) := dp W (outside U j) zero K 0
def cache (W U : Mask) (K : ℕ) (j : Cut) (v : Bool) :=
  (ext W U K j).biUnion fun t =>
    (inside U j).powerset.biUnion fun V =>
      (dp (rest W t.2.1 j v) V zero (K-t.1) 0).image (fun r => (V,t,r))

theorem stored {t r : Summary}
    (m : t ∈ dp W (outside U j) zero i 0) (l : i ≤ K)
    (s : V ⊆ inside U j) (p : k ≤ i-t.1)
    (d : r ∈ dp (rest W t.2.1 j v) V zero k 0) :
    (V,t,r) ∈ cache W U K j v :=
  mem_biUnion.mpr ⟨t,dp_sub Subset.rfl l m,
    mem_biUnion.mpr ⟨V,mem_powerset.mpr s,
      mem_image_of_mem _ (dp_sub Subset.rfl (p.trans (Nat.sub_le_sub_right l _)) d)⟩⟩

def pack (z : Mask × State × State) := (z.1,forget z.2.1,forget z.2.2)

theorem cache_bound (W U : Mask) (K : ℕ) (j : Cut) (v : Bool) :
    (cache W U K j v).card ≤ 2^U.card * (traces W U K j v).card := by
  let R := U.powerset ×ˢ traces W U K j v
  have sub : cache W U K j v ⊆ R.image pack := by
    intro z hz
    obtain ⟨t,m,h⟩ := mem_biUnion.mp hz
    obtain ⟨V,vm,r⟩ := mem_biUnion.mp h
    obtain ⟨a,ma,rfl⟩ := mem_image.mp r
    have q := mem_powerset.mp vm
    rw [ext,dp_eq] at m
    obtain ⟨s,w,rfl⟩ := mem_image.mp m
    have d := dp_sub q (le_refl _) ma
    rw [dp_eq] at d
    obtain ⟨b,t,rfl⟩ := mem_image.mp d
    have joined : (s,b) ∈ traces W U K j v :=
      mem_biUnion.mpr ⟨s,w,mem_image_of_mem _ t⟩
    exact mem_image.mpr ⟨(V,s,b),
      mem_product.mpr ⟨mem_powerset.mpr (q.trans (filter_subset _ _)),joined⟩,rfl⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simp only [R,card_product,card_powerset,le_refl]

def dividedSize (W U : Mask) (K : ℕ) (j : Cut) :=
  (ext W U K j).card + (cache W U K j true).card + (cache W U K j false).card

theorem divided_bound (W U : Mask) (K : ℕ) (j : Cut) :
    dividedSize W U K j ≤ 2^U.card * splitSize W U K j := by
  unfold dividedSize splitSize
  rw [mul_add,mul_add,mul_add]
  have z : (ext W U K j).card ≤ (outsideStates W U K j).card := dp_card
  have m := z.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2) (n:=U.card)))
  exact (Nat.add_le_add (Nat.add_le_add m (cache_bound _ _ _ _ _))
    (cache_bound _ _ _ _ _)).trans (Nat.le_add_right _ _)

def cells (W U : Mask) (k : ℕ) :=
  let J := cuts (width k)
  (∑ D ∈ J.powerset, (dp W U (charge J D) k (J.card*(threshold k-1))).card)
    + ∑ j ∈ J, dividedSize W U (k-threshold k) j

theorem cells_bound (W U : Mask) (k : ℕ) :
    cells W U k ≤ 2^U.card * work W U k := by
  unfold cells work
  dsimp only
  rw [mul_add,mul_sum,mul_sum]
  exact Nat.add_le_add (sum_le_sum fun _ _ =>
    dp_card.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
    (sum_le_sum fun _ _ => divided_bound _ _ _ _)


def database (C k : ℕ) :=
  ∑ U ∈ (Icc 1 (C*k)).powerset, cells (range (period U)) U k

theorem database_le (C k : ℕ) :
    database C k ≤ (2^C)^k * allPools C k := by
  unfold database allPools subtotal
  rw [←pow_mul,mul_sum]
  refine sum_le_sum fun U m => (cells_bound _ _ _).trans (Nat.mul_le_mul_right _ ?_)
  have l := card_le_card (mem_powerset.mp m)
  rw [Nat.card_Icc] at l
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scalar_finite_saving {k y C c : ℕ} (cp : 1 ≤ C)
    (hk : 3 ≤ k) (hc : Real.exp 1 ≤ (c:ℝ)) (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (hr : y * y^(16*C+1) ≤ width k) :
    database C k * y^(k/16) ≤ (2^C * (2^C * (1280 * 16^C * C * c)))^k * k.factorial := by
  refine (Nat.mul_le_mul_right _ (database_le C k)).trans ?_
  rw [mul_pow (2^C),mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (batch_finite_saving cp hk hc hy hl hr)

theorem scalar_saving (C D : ℕ) (cp : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop, database C k * D^k ≤ k.factorial := by
  filter_upwards [all_pools_saving C (2^C*D) cp] with k h
  refine (Nat.mul_le_mul_right _ (database_le C k)).trans ?_
  rwa [mul_comm _ (allPools C k),mul_assoc,←mul_pow]

theorem scalar_comparison (C D : ℕ) (cp : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ S : Mask, (∀ d ∈ S, 1 < d) → S.card = k →
      database C k * D^k < ∏ d ∈ S, d := by
  filter_upwards [scalar_saving C D cp,eventually_ge_atTop 1] with k b kp
  intro S hs ck
  apply lt_of_le_of_lt b
  apply lt_of_lt_of_le _ (raw_assignments hs ck)
  rw [Nat.factorial_succ]
  exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)

end
end Erdos1189.Grid.Scalar
