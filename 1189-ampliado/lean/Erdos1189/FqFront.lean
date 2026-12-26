import Erdos1189.FqHits

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

open Filter

variable {k x n j q L : ℕ} {S A D H : Mask} {c : Piece → ℕ}
    {a : Grid.Choice} {o : Option ℕ}

open Shell Transport Direct Split

/-! Any large scanned list has failed the initial small test.
In particular a winning second pass cannot encode arbitrary candidates
in its deletion flags. -/

variable {R : Mask}

theorem node_front (l : 5 ≤ k) (s : ∀ i ∈ D, 1 < i)
    (a : A ∈ (node scan k D).2) (u : k ≤ A.card) :
    ¬ IsCoveringSet (front k A) := by
  intro w
  have b := (node_inside a).1
  have p := ((scan_ok k (front k D) (fun _ m => s _ (mem_inter.mp m).1)).1).mpr
    (extend_cover w (fun _ m => s _ (mem_inter.mp m).1)
      (inter_subset_inter b Subset.rfl))
  simp only [node,ite_eq_left p] at a
  split at a
  · simp at a
  · obtain rfl := Multiset.mem_singleton.mp a
    exact (front_lt l).not_ge u

theorem tree_front (l : 5 ≤ k) (s : ∀ i ∈ D, 1 < i)
    (a : A ∈ (tree scan k n R D).2) (u : k ≤ A.card) :
    ¬ IsCoveringSet (front k A) := by
  induction n generalizing D R with
  | zero => simp [tree] at a
  | succ n ih =>
    rw [tree] at a
    dsimp only at a
    split at a
    · exact node_front l s a u
    · split at a
      · exact node_front l s a u
      · rcases Multiset.mem_add.mp a with e|e
        · exact node_front l s e u
        obtain ⟨B,t,h⟩ := Multiset.mem_sum.mp e
        exact ih (fun _ m => s _ (zone_inside t m)) h

theorem loop_front (l : 5 ≤ k) (a : A ∈ (loop scan k n x).2) (u : k ≤ A.card) :
    ¬ IsCoveringSet (front k A) := by
  induction n generalizing x with
  | zero => simp [loop] at a
  | succ n ih =>
    have now (m : A ∈ (attempt scan k x).2) : ¬ IsCoveringSet (front k A) := by
      simp only [attempt] at m
      split at m
      · exact tree_front l (Hull.valid _) m u
      · simp at m
    rw [loop] at a
    dsimp only at a
    split at a
    · rcases Multiset.mem_add.mp a with e|e
      · exact now e
      exact ih e
    · exact now a

theorem failed_front (l : 5 ≤ k) (a : A ∈ (safeRun k).2) (u : k ≤ A.card) :
    ¬ IsCoveringSet (front k A) := by
  rw [run_same,fixedRun,ite_eq_left l] at a
  exact loop_front l a u

theorem ready_wins (s : ∀ i ∈ D, 1 < i) :
    ready k D (range (period D)) ↔ IsCoveringSet D := by
  rw [ready_iff,guarded_eq]
  exact (scan_ok k D s).1

end
end Erdos1189.Fixed
