import Erdos1189.Size

/-! The two tables for a split are projected before joining. These
counts include a local record once per common exterior state. -/
namespace Erdos1189.Grid
open Finset
noncomputable section

def outsideStates (W U : Mask) (K : ℕ) (j : Cut) := table W (outside U j) full zero K 0
def localStates (W U : Mask) (K : ℕ) (j : Cut) (s : State) (v : Bool) :=
  table (rest W s.2.1 j v) (inside U j) full zero (K - s.1.card) 0

def traces (W U : Mask) (K : ℕ) (j : Cut) (v : Bool) : Finset (State × State) :=
  (outsideStates W U K j).biUnion fun s => (localStates W U K j s v).image (Prod.mk s)

def pairs (W U : Mask) (K : ℕ) (j : Cut) : Finset (State × Mask × Mask) :=
  (outsideStates W U K j).biUnion fun s =>
    let F (v : Bool) := localBills (rest W s.2.1 j v) (inside U j) (K - s.1.card)
    (F true ×ˢ F false).image (Prod.mk s)

theorem limited_le (c : Price) (B : Mask) (d : ℕ) : (limited c B d).card ≤ d := by
  unfold limited
  split
  · exact (card_range _).le
  · exact (card_filter_le _ _).trans (card_range _).le

theorem plain_bound {U : Mask} {x : ℕ} (W : Mask) (K : ℕ)
    (pos : 0 < x) (le : ∀ d ∈ U, d ≤ x) :
    (table W U full zero K 0).card ≤ 4^U.card * x^K := by
  rw [← mul_one (table ..).card]
  apply entries_bound
  intro S hs sk B _ _
  rw [mul_one]
  exact (prod_le_pow_card S _ x fun d hd =>
    (limited_le _ _ _).trans (le _ (hs hd))).trans (Nat.pow_le_pow_right pos sk)

theorem trace_bound {U : Mask} {x : ℕ} (W : Mask) (K : ℕ) (j : Cut) (v : Bool)
    (pos : 0 < x) (le : ∀ d ∈ U, d ≤ x) :
    (traces W U K j v).card ≤ 8^U.card * x^K := by
  let V := U.powerset.filter fun S => S.card ≤ K
  let g (s : State) := (localStates W U K j s v).image (Prod.mk s)
  let f (S : Mask) := (images W zero S full).biUnion g
  have sub : traces W U K j v ⊆ V.biUnion f := by
    intro z hz
    obtain ⟨s,hs,hh⟩ := mem_biUnion.mp hz
    obtain ⟨⟨ks,_⟩,su,a,reg,he⟩ := mem_table.mp hs
    have ss : s.1 ⊆ U := su.trans (filter_subset _ _)
    have si : s ∈ images W zero s.1 full :=
      he.symm ▸ (in_images (W:=W) (c:=zero) reg)
    exact mem_biUnion.mpr ⟨s.1,mem_filter.mpr ⟨mem_powerset.mpr ss,ks⟩,
      mem_biUnion.mpr ⟨s,si,hh⟩⟩
  have cardf (S) (hs : S ∈ V) : (f S).card ≤ 4^U.card*x^K := by
    obtain ⟨su,sk⟩ := mem_filter.mp hs
    have h1 : (images W zero S full).card ≤ x^S.card := by
      refine (size_images _ _ _ _).trans (prod_le_pow_card S _ x ?_)
      exact fun d hd => (card_range d).le.trans (le _ (mem_powerset.mp su hd))
    have h2 (s) (hz : s ∈ images W zero S full) : (g s).card ≤ 4^U.card * x^(K-S.card) := by
      have hh : s.1 = S := by obtain ⟨_,_,rfl⟩ := mem_image.mp hz; rfl
      refine card_image_le.trans ?_
      unfold localStates
      rw [hh]
      exact (plain_bound _ _ pos (fun d hd => le d (mem_filter.mp hd).1 :
        ∀ d ∈ inside U j, d ≤ x)).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 4) (card_filter_le _ _)))
    calc
      _ ≤ _ := card_biUnion_le_card_mul _ g _ h2
      _ ≤ x^S.card * (4^U.card * x^(K-S.card)) := Nat.mul_le_mul_right _ h1
      _ = _ := by rw [mul_left_comm,← pow_add,Nat.add_sub_of_le sk]
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ f _ cardf).trans ?_)
  rw [show (8:ℕ) = 2*4 by decide,mul_pow, mul_assoc]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_powerset _).le)

theorem exterior_bound {U : Mask} {x : ℕ} (W : Mask) (K : ℕ) (j : Cut)
    (pos : 0 < x) (le : ∀ d ∈ U, d ≤ x) :
    (outsideStates W U K j).card ≤ 4^U.card * x^K :=
  (plain_bound _ _ pos (fun d hd => le d (mem_filter.mp hd).1 :
    ∀ d ∈ outside U j, d ≤ x)).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 4) (card_filter_le _ _)))

theorem pairs_bound {U : Mask} {x : ℕ} (W : Mask) (K : ℕ) (j : Cut)
    (pos : 0 < x) (le : ∀ d ∈ U, d ≤ x) :
    (pairs W U K j).card ≤ 16^U.card * x^K := by
  have hb (H : Mask) (n) : (localBills H (inside U j) n).card ≤ 2^U.card := by
    rw [← card_powerset]
    exact card_le_card fun _ h => mem_powerset.mpr ((mem_local.mp h).1.trans (filter_subset _ _))
  unfold pairs
  refine (card_biUnion_le_card_mul _ _ (2^U.card*2^U.card) ?_).trans ?_
  · intro s hs
    exact card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul (hb _ _) (hb _ _)))
  · refine (Nat.mul_le_mul_right _ (exterior_bound W K j pos le)).trans ?_
    rw [← mul_pow, mul_right_comm, ← mul_pow]
    exact le_rfl

end
end Erdos1189.Grid
