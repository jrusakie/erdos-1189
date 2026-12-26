import Erdos1189.FdStrong
import Erdos1189.FcFund

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

/-! The second component of a tree is a multiset, including repeated
scans. Any additive charge can be paid at distinct upper endpoints. -/

theorem debit_tree (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (s : D ⊆ U) (u : strong k q b U D)
    (j : R ⊆ D) (a : Multiset Mask →+ ℕ) (w : Mask → ℕ)
    (g : ∀ H ⊆ U, strong k q b U H → a (node f k H).2 ≤ w H) :
    a (tree f k n R D).2 ≤ ∑ A ∈ band R D, w A := by
  induction n generalizing D R with
  | zero => simp [tree]
  | succ n ih =>
    have v₁ : a (node f k D).2 ≤ ∑ A ∈ band R D, w A :=
      (g _ s u).trans (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _)
        (mem_band.mpr ⟨j,Subset.rfl⟩))
    rw [tree]
    dsimp only
    split
    · exact v₁
    next G z =>
      split
      · exact v₁
      · obtain ⟨h,_,_⟩ := node_some t l (fun i r => v i (s r)) u.1 z
        apply le_trans _ (zone_sum j (sub_leads h) w k)
        rw [map_add,map_sum]
        refine Nat.add_le_add (g _ s u) (sum_le_sum fun B c => ?_)
        exact ih ((zone_inside c).trans s) (strong_child p e t v s u z c) (carve_sound c).1.1

def rootTree (f : Probe) (k : ℕ) (U : Mask) := tree f k (U.card+1) ∅ U

theorem self_strong (q b : ℕ) (h : k ≤ U.card) : strong k q b U U :=
  ⟨h,fun _ => Or.inl (by simp)⟩

theorem cost_root (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (h : k ≤ U.card) :
    (rootTree f k U).2.card ≤ cap k q b U := by
  let w := fun H => if possible k q b U H then H.card+2-k else 0
  have g : ∀ H ⊆ U, strong k q b U H → (node f k H).2.card ≤ w H := by
    intro H _ j
    simp only [w,ite_eq_left j.implies]
    exact node_size _ _ _ j.1
  refine (debit_tree (n:=U.card+1) p e t l v Subset.rfl (self_strong q b h)
    (empty_subset _) Multiset.cardHom w g).trans ?_
  rw [cap,sum_filter]
  exact sum_le_sum_of_subset (filter_subset _ _)

def scarce (q b : ℕ) (A : Mask) := (Icc 2 b \ A).card < q
def unusual (q b : ℕ) : Multiset Mask →+ ℕ where
  toFun s := (s.filter (scarce q b)).card
  map_zero' := by simp
  map_add' := by simp [Multiset.filter_add]

theorem unusual_node (u : strong k q b U D) (s : D ⊆ U) :
    unusual q b (node f k D).2 ≤
      if D ∈ Fc.exception k U then Fc.charge k D else 0 := by
  change ((node f k D).2.filter (scarce q b)).card ≤ _
  split
  · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (node_size _ _ _ u.1)
  next z =>
    suffices h : (node f k D).2.filter (scarce q b) = 0 by simp [h]
    apply Multiset.filter_eq_nil.mpr
    intro A a r
    have d : scarce q b D :=
      lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (node_inside a).1)) r
    apply z
    rcases u.implies.2 d with small|tall
    · exact mem_union_left _ (mem_image.mpr
        ⟨U \ D,mem_powerset.mpr small,Finset.sdiff_sdiff_eq_self s⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr s,tall⟩)

theorem unusual_root (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (h : k ≤ U.card) (z : 2*U.card ≤ 3*k) :
    unusual q b (rootTree f k U).2 ≤ Fc.fee k U.card := by
  let w := fun (D : Mask) => if D ∈ Fc.exception k U then Fc.charge k D else 0
  refine (debit_tree (n:=U.card+1) p e t l v Subset.rfl (self_strong q b h)
    (empty_subset _) (unusual q b) w (fun _ s u => unusual_node u s)).trans ?_
  unfold w
  rw [←sum_filter]
  exact (sum_le_sum_of_subset (fun _ a => (mem_filter.mp a).2)).trans (Fc.exceptions_le z)

end
end Erdos1189.Fixed
