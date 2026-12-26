import Erdos1189.SearchRank
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! No matter how many words have that grade, at most s+1 reach the
next layer if the current vector is supplied on s keys. -/

variable {G : Type} [DecidableEq G] [DecidableEq R]
    (group : Index → G)

theorem width (R : Type) [Field R] [DecidableEq R] (M a : List Index) (D : Mask)
    (r : ℕ) (g : G) :
    (part group g (compact group (signal R r D M) a)).length ≤ M.length + 1 := by
  classical
  let Z : Finset (Chain R Unit) :=
    insert (cell 0 []) (M.toFinset.image (fun i => cell (code i) []))
  have small : Z.card ≤ M.length + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      (card_image_le.trans (List.toFinset_card_le M)) _)
  let V := Submodule.span R (↑Z : Set (Chain R Unit))
  have v (t : List Index) (s : ∀ i ∈ t, i ∈ M) :
      readOver (RingHom.id R) Unit (t.map fun b => (code b,1)) ∈ V := by
    induction t with
    | nil => exact V.zero_mem
    | cons b c ih =>
      rw [List.map_cons,readOver]
      exact V.add_mem (V.smul_mem _ (Submodule.subset_span
        (mem_insert_of_mem (mem_image_of_mem _ (List.mem_toFinset.mpr (s b List.mem_cons_self))))))
        (ih fun i m => s i (List.mem_cons_of_mem _ m))
  apply (rank group (signal R r D M) g a).trans
  apply le_trans _ small
  apply bounded
  intro b
  rw [signal,readOver]
  exact V.add_mem (V.smul_mem _ (Submodule.subset_span (mem_insert_self ..)))
    (v _ fun _ j => (List.mem_filter.mp j).1)

end Erdos1189.Search
