import Erdos1189.GapBracket
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! Equality of actual dimensions. State with addition to avoid any
ambiguity about truncation, including for the empty sites or degree. -/

noncomputable def rank (K : Type) [Field K] (F : List Col) :=
  Module.finrank K (space K Unit F)

theorem identity (K : Type) [Field K] [CharZero K]
    (v : ∀ i ∈ U, 1 < i) (l : ∀ i ∈ U, i ≤ m+2) (t : k ≤ m) :
    let F := table U k (m+1)
    let G := repeatAt U (table U (k-1) (m+1))
    let J := names U k m
    rank K (J.map point ++ F) + rank K G =
      rank K (J.map joint ++ G) + rank K F +
        ((U.powersetCard k).filter IsIrreducibleCoveringSet).card := by
  dsimp only [rank]
  rw [dimension,dimension]
  have z := balance v l t
  rw [survivors,spoiled] at z
  rw [z]
  ac_rfl

theorem formula (K : Type) [Field K] [CharZero K] (k x : ℕ) :
    let U := Profile.core k x
    let m := max k (x-2)
    let F := table U k (m+1)
    let G := repeatAt U (table U (k-1) (m+1))
    let J := names U k m
    rank K (J.map point ++ F) + rank K G =
      rank K (J.map joint ++ G) + rank K F + mass k x := by
  rw [measured]
  apply identity K (fun i z => proper k x i (Profile.contained k x z)) _ (le_max_left _ _)
  intro i z
  have t := (mem_Icc.mp (mem_filter.mp (Profile.contained k x z)).1).2
  omega

end Erdos1189.RankGap
