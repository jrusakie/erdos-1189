import Erdos1189.GapIsolation
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! The two rank increments give an unsigned exact count of
irreducible supports. No witness is counted and no deletion test
appears in the rule. -/

def survivors (U : Mask) (k m : ℕ) :=
  gain (table U k (m+1)) ((names U k m).map point)

def spoiled (U : Mask) (k m : ℕ) :=
  gain (repeatAt U (table U (k-1) (m+1))) ((names U k m).map joint)

def census (U : Mask) (k m : ℕ) := survivors U k m - spoiled U k m

theorem number (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2) (t : k ≤ m) :
    survivors U k m = ((U.powersetCard k).filter IsCoveringSet).card := by
  have η := Complex.isPrimitiveRoot_exp _ (period_ne v)
  exact total (fun _ y => absent η v l t y) (fun _ y f => separates η v y f (m+1)) v l

theorem unwanted (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2) (t : k ≤ m) :
    spoiled U k m = ((U.powersetCard k).filter prior).card := by
  have η := Complex.isPrimitiveRoot_exp _ (period_ne v)
  exact total (fun _ y => falls η v l t y) (fun _ y f => rises η v y f (m+1)) v l

theorem balance (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2) (t : k ≤ m) :
    survivors U k m =
      spoiled U k m + ((U.powersetCard k).filter IsIrreducibleCoveringSet).card := by
  have e : ((U.powersetCard k).filter IsCoveringSet).filter prior =
      (U.powersetCard k).filter prior := by
    ext S
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    obtain ⟨s,_⟩ := mem_powersetCard.mp h.1
    obtain ⟨i,_,c⟩ := h.2
    exact extend_cover c (fun j h => v j (s h)) (erase_subset _ _)
  have f : ((U.powersetCard k).filter IsCoveringSet).filter (fun S => ¬ prior S) =
      (U.powersetCard k).filter IsIrreducibleCoveringSet := by
    ext S
    simp only [mem_filter,irreducible_iff_deletions,prior,not_exists,not_and,and_assoc]
  rw [number v l t,unwanted v l t,←e,←f,card_filter_add_card_filter_not]

theorem exact_count (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2) (t : k ≤ m) :
    census U k m = ((U.powersetCard k).filter IsIrreducibleCoveringSet).card := by
  rw [census,balance v l t,Nat.add_sub_cancel_left]

end Erdos1189.RankGap
