import Erdos1189.ShellBudget

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}


/-! No effective compactness constant is an input to the algorithm.
The bound is uniform over all finite pools admitting a winner. -/

variable {q b : ℕ}

def Short (q b : ℕ) :=
  ∀ D : Mask, IsCoveringSet D → (Icc 2 b \ D).card < q →
    ∃ G : Mask, IsCoveringSet G ∧ G ⊆ D ∧ G ⊆ Icc 2 b

def avoids (F : Mask) := ∃ G : Mask, IsCoveringSet G ∧ Disjoint G F

def exampleFor (F : Mask) : Mask :=
  if h : avoids F then Classical.choose h else ∅

theorem example_ok (w : avoids R) : IsCoveringSet (exampleFor R) ∧ Disjoint (exampleFor R) R := by
  rw [exampleFor,dite_eq_left w]
  exact Classical.choose_spec w

theorem short_exists (q : ℕ) : ∃ b : ℕ, 2 ≤ b ∧ Short q b := by
  induction q with
  | zero => exact ⟨2,le_rfl,fun _ _ h => by omega⟩
  | succ q ih =>
    obtain ⟨b,t,u⟩ := ih
    let Y := (Icc 2 b).powerset
    let m := b + Y.sup (fun F => height (exampleFor F))
    have v : Icc 2 b ⊆ Icc 2 m := Icc_subset_Icc_right (Nat.le_add_right _ _)
    refine ⟨m,le_trans t (Nat.le_add_right _ _),fun D w h => ?_⟩
    let F := Icc 2 b \ D
    by_cases c : F.card < q
    · obtain ⟨G,g,s,i⟩ := u D w c
      exact ⟨G,g,s,i.trans v⟩
    have e : F = Icc 2 m \ D :=
      eq_of_subset_of_card_le (sdiff_subset_sdiff v Subset.rfl) (by omega)
    have a : avoids F := ⟨D,w,disjoint_left.mpr fun _ l u => (mem_sdiff.mp u).2 l⟩
    obtain ⟨g,d⟩ := example_ok a
    have r : exampleFor F ⊆ Icc 2 m := by
      intro i l
      have j : F ∈ Y := mem_powerset.mpr sdiff_subset
      exact mem_Icc.mpr ⟨g.1 _ l,(below_height l).trans (le_trans
        (le_sup (f:=fun T => height (exampleFor T)) j) (Nat.le_add_left _ _))⟩
    refine ⟨_,g,fun i l => ?_,r⟩
    by_contra n
    exact disjoint_left.mp d l (e.symm ▸ mem_sdiff.mpr ⟨r l,n⟩)

theorem low_card (s : A ⊆ Icc 2 b) : A.card ≤ b := by
  have v := card_le_card s
  rw [Nat.card_Icc] at v
  omega

theorem omitted (p : Short q b) (w : IsIrreducibleCoveringSet A) (c : b < A.card) :
    q ≤ (Icc 2 b \ A).card := by
  by_contra! h
  obtain ⟨G,g,s,r⟩ := p _ w.1 h
  exact w.2 _ ⟨s,fun v => c.not_ge ((card_le_card v).trans (low_card r))⟩ g

theorem small_answer (p : Short q b) (c : b ≤ k) (v : ∀ i ∈ D, 1 < i)
    (e : (Icc 2 b \ D).card < q) (z : Grid.Stream.query k D = some A) :
    A ⊆ Icc 2 b := by
  rw [Grid.Stream.query_eq] at z
  obtain ⟨⟨s,_,w⟩,o⟩ := Tiling.ask_info v z
  have wD : IsCoveringSet D := by
    obtain ⟨_,a,r⟩ := w
    refine ⟨v,a,fun y => ?_⟩
    obtain ⟨d,l,g⟩ := r y
    exact ⟨d,s l,g⟩
  obtain ⟨G,g,d,r⟩ := p D wD e
  have a := (o G ⟨d,(low_card r).trans c,g⟩).1
  intro i l
  exact mem_Icc.mpr ⟨v _ (s l),(below_height l).trans (a.trans
    (height_le fun _ t => (mem_Icc.mp (r t)).2))⟩

end
end Erdos1189.Shell
