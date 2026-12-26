import Erdos1189.FdEffort

/-! A returned list of length k must have been scanned. This assertion
does not extend to an arbitrary output of a descent. Its last erasure
can produce a list of length k-1 with no further scan. -/
namespace Erdos1189.Fixed
open Finset Grid Transport Direct Split Tiling Shell
open scoped Classical

variable {k x n : ℕ} {R D A : Mask} {f : Probe}

private theorem fall_charged (h : D.card+1 ≤ k+n) (c : A.card = k) :
    (fall f k n D).1 = some A → A ∈ (fall f k n D).2 := by
  induction n generalizing D with
  | zero =>
    simp only [fall]
    intro e
    obtain rfl := Option.some.inj e
    omega
  | succ n ih =>
    simp only [fall]
    split
    · split
      next b =>
        have g := (mem_filter.mp (min'_mem _ b)).1
        have u := card_pos.mpr ⟨_,g⟩
        intro e
        refine Multiset.mem_cons_of_mem (ih ?_ e)
        rw [card_erase_of_mem g]
        omega
      · exact fun e => Multiset.mem_singleton.mpr (Option.some.inj e).symm
    · simp

private theorem node_charged (c : A.card = k) :
    (node f k D).1 = some A → A ∈ (node f k D).2 := by
  simp only [node]
  split
  next b =>
    intro e
    obtain rfl := Option.some.inj e
    unfold edge at b
    omega
  · split
    · exact fun e => Multiset.mem_singleton.mpr (Option.some.inj e).symm
    · split
      · simp
      · intro e
        exact Multiset.mem_cons_of_mem (fall_charged (by omega) c e)

theorem tree_charged (c : A.card = k) :
    A ∈ (tree f k n R D).1 → A ∈ (tree f k n R D).2 := by
  induction n generalizing R D with
  | zero => simp [tree]
  | succ n ih =>
    rw [tree]
    dsimp only
    split
    · simp
    next G z =>
      split
      · intro e
        obtain rfl := mem_singleton.mp e
        exact node_charged c z
      · intro e
        obtain ⟨B,hb,m⟩ := mem_biUnion.mp (best_OK e).1
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨B,hb,ih m⟩))

private theorem attempt_charged (c : A.card = k) :
    (attempt f k x).1 = some A → A ∈ (attempt f k x).2 := by
  simp only [attempt]
  split
  · split
    next v =>
      intro e
      obtain rfl := Option.some.inj e
      exact tree_charged c (readOne_info v).1
    · simp
  · simp

private theorem loop_charged (c : A.card = k) :
    (loop f k n x).1 = some A → A ∈ (loop f k n x).2 := by
  induction n generalizing x with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop]
    dsimp only
    split
    · intro e
      exact Multiset.mem_add.mpr (.inr (ih e))
    next B z =>
      intro e
      obtain rfl := Option.some.inj e
      exact attempt_charged c z

theorem fixed_charged (l : 5 ≤ k) (c : A.card = k) :
    (fixedRun k).1 = some A → A ∈ (fixedRun k).2 := by
  rw [fixedRun,ite_eq_left l]
  exact loop_charged c

end Erdos1189.Fixed
