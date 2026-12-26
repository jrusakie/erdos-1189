import Erdos1189.ScalarChange
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
/-! An arbitrary field of characteristic prime to the period suffices.
The search never constructs a root or a scalar extension. -/
namespace Erdos1189.Modular
open Finset Erdos1189.Span Erdos1189.Row Erdos1189.Phase
variable {R K : Type} [Field R] [Field K] {L k m i j n r d p : ℕ} {S T U D : Finset ℕ}
    {u : List ℕ} {b c e : Index} {ξ : K} {C : Col} {F : List Col}

def initial (R : Type) [Field R] [DecidableEq R] (F : List Col) (e : Index) :=
  accepts (F.map (castUnit R)) [(e,1)]

variable (R : Type) [Field R] [DecidableEq R]

theorem root_test (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (φ : R →+* K) (f : u.Nodup) :
    initial R (Phase.matrix L k r u) 0 = true ↔ certificate (Phase.marks L ξ) k u r := by
  rw [initial,accepts_over φ ↥(range L),change_space φ _ (grid_ones f),readOver,readOver,
    add_zero,map_one,one_smul]
  refine ⟨fun g => unproject p η f g,fun g => ?_⟩
  simpa only [project_origin] using projected_mem p η f g

theorem plain (p : 0 < L) (w : (L : R) ≠ 0) (v : ∀ i ∈ U, i ∣ L) :
    initial R (Phase.matrix L k k (U.sort (· ≤ ·))) 0 = true ↔
      ¬∃ S ⊆ U, S.card ≤ k ∧ Grid.Possible (range L) S := by
  let _ : NeZero (L : R) := ⟨w⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) L
  rw [root_test R p η (algebraMap R _) (sort_nodup _ _),
    certificate_iff (marks_nonzero (η.ne_zero p.ne') L) (sort_nodup _ _),
    sort_toFinset,Phase.encoded p η v]

theorem flag (p : ∀ i ∈ U, 1 < i) (w : (period U : R) ≠ 0)
    (h : e ∈ rows U k) :
    initial R (diagonal U k) e = false ↔ IsCoveringSet e.support := by
  let _ : NeZero (period U : R) := ⟨w⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period U)
  rw [initial,outside_over (algebraMap R (AlgebraicClosure R)) e _ row_ones,outside_iff η p h]

variable {P : Finset ℕ → Prop} [DecidablePred P]

def screen (P : Finset ℕ → Prop) [DecidablePred P] (F : List Col) :=
  decide (P ∅) && !(initial R (F.map (keep P)) 0)

theorem filtered (P : Finset ℕ → Prop) [DecidablePred P] (F : List Col)
    (h : Ones F) (L : ℕ) :
    screen R P F = true ↔ pass (AlgebraicClosure R) L P F := by
  rw [screen,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',initial,
    outside_over (algebraMap R (AlgebraicClosure R)) 0 L (keep_ones P h)]
  rfl

theorem early (p : ∀ i ∈ U, 1 < i) (w : (period U : R) ≠ 0) (d : Down P)
    (t : ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S) (r : ℕ) :
    screen R P (table U k r) = true := by
  let _ : NeZero (period U : R) := ⟨w⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period U)
  exact (filtered R P _ (grid_ones (sort_nodup _ _)) (period U)).mpr
    (pass_complete η p d t r)

theorem criterion (p : ∀ i ∈ U, 1 < i) (w : (period U : R) ≠ 0) (d : Down P) (t : k ≤ m) :
    screen R P (table U k (m+1)) = true ↔
      ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S := by
  let _ : NeZero (period U : R) := ⟨w⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period U)
  refine ⟨fun g => ?_,fun h => early R p w d h _⟩
  exact pass_sound η p t
    ((filtered R P _ (grid_ones (sort_nodup _ _)) (period U)).mp g)

end Erdos1189.Modular
