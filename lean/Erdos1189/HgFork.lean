import Erdos1189.HgSeal

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! Split by the first absent label of G. The child may lose
many other labels under stabilization. -/

def branch (G R D : Mask) (d : ℕ) :=
  shrinkTo (R ∪ G.filter (· < d)) (D.erase d)

def forks (k : ℕ) (G R D : Mask) :=
  if k < D.card then ((G \ R).image (branch G R D)).filter (admitted k) else ∅

theorem mem_forks :
    B ∈ forks k G R D ↔ k < D.card ∧ admitted k B ∧
      ∃ d ∈ G \ R, branch G R D d = B := by
  by_cases e : k < D.card <;> simp [forks,e,and_comm]

theorem fork_count (h : G ⊆ D) : (forks k G R D).card ≤ D.card := by
  rw [forks]
  split
  · exact (card_filter_le _ _).trans (card_image_le.trans (card_le_card (sdiff_subset.trans h)))
  · simp

theorem fork_sub (s : G ⊆ D) (u : B ∈ forks k G R D) : R ⊆ B.1 ∧ B.2 ⊂ D := by
  obtain ⟨_,_,d,hd,rfl⟩ := mem_forks.mp u
  exact ⟨subset_union_left, ⟨(shrink _).trans (erase_subset _ _),
    fun t => notMem_erase _ _ (shrink _ (t (s (mem_sdiff.mp hd).1)))⟩⟩

theorem fork_good (v : faced k R D) (u : B ∈ forks k G R D) : Good k B.1 B.2 := by
  obtain ⟨_,a,d,_,rfl⟩ := mem_forks.mp u
  exact ⟨a,closed _,face_mono v ((shrink _).trans (erase_subset _ _)) subset_union_left⟩

theorem fork_choose (w : IsIrreducibleCoveringSet A) (c : A.card = k)
    (r : R ⊆ A) (s : A ⊆ D) (u : G ⊆ D) (v : ¬ G ⊆ A) :
    ∃ B ∈ forks k G R D, R ⊆ B.1 ∧ B.1 ⊆ A ∧ A ⊆ B.2 := by
  have t : k < D.card := by
    rw [← c]
    exact card_lt_card ⟨s,fun h => v (u.trans h)⟩
  have z : (G \ A).Nonempty := sdiff_nonempty.mpr v
  let d := (G \ A).min' z
  have m : d ∈ G ∧ d ∉ A := mem_sdiff.mp (min'_mem _ _)
  have l : R ∪ G.filter (· < d) ⊆ A := by
    refine union_subset r ?_
    intro i hi
    obtain ⟨h,g⟩ := mem_filter.mp hi
    by_contra a
    exact g.not_ge (min'_le _ _ (mem_sdiff.mpr ⟨h,a⟩))
  have b : A ⊆ D.erase d := fun _ h => mem_erase.mpr
    ⟨fun e => m.2 (e ▸ h),s h⟩
  exact ⟨branch G R D d, mem_forks.mpr ⟨t,valid_shrink w c l b,d,
    mem_sdiff.mpr ⟨m.1,fun j => m.2 (r j)⟩,rfl⟩,subset_union_left,l,preserve w b⟩

theorem fork_order {i j : ℕ} (a : i ∈ G)
    (u : A ∈ interior (branch G R D i)) (v : A ∈ interior (branch G R D j)) : j ≤ i := by
  by_contra! h
  have m := (inter_shrink v).1 (mem_union_right _ (mem_filter.mpr ⟨a,h⟩))
  exact notMem_erase _ _ ((inter_shrink u).2 m)

theorem fork_disjoint (k : ℕ) (G R D : Mask) :
    Set.PairwiseDisjoint ↑(forks k G R D) interior := by
  intro B b C c ne
  obtain ⟨_,_,d,h,rfl⟩ := mem_forks.mp b
  obtain ⟨_,_,e,g,rfl⟩ := mem_forks.mp c
  apply disjoint_left.mpr
  intro A u v
  exact ne (congrArg (branch G R D) (le_antisymm (fork_order (mem_sdiff.mp g).1 v u)
    (fork_order (mem_sdiff.mp h).1 u v)))

end Erdos1189.Sieved
