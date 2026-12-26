import Erdos1189.SweepPrint
/-! The origin vector on every unblocked row is obtained using only pivot columns. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

variable [DecidableEq R] {F : List (Raw R × R)} {B : Raw R} {φ : R →+* K}
variable {s : State R}

def weights (F : List (Raw R × R)) (b : Index) := predict F [(b,1)]
def keys (F : List (Raw R × R)) := (F.map (fun q => indexOf q.1)).toFinset

theorem read_weights (φ : R →+* K) (F : List (Raw R × R)) (b : Index) :
    φ (weights F b) = response φ F (cell b []) := by
  rw [weights,prediction]
  simp [readOver]

theorem inactive (h : b ∉ keys F) : weights F b = 0 := by
  let φ := RingHom.id R
  change φ (weights F b) = 0
  rw [read_weights φ]
  induction F with
  | nil => simp [response]
  | cons u F ih =>
    rcases u with ⟨B,t⟩
    have q : b ≠ indexOf B := fun y => h (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,List.mem_cons_self,y.symm⟩))
    have v : cell (K:=R) (Z:=Unit) b [] (indexOf B,[]) = 0 := by simp [cell,q]
    have w : eraseRow φ B (cell b []) = cell b [] := by
      change Span.residual φ B (cell b []) = cell b []
      rw [Span.residual,v,zero_div,zero_smul,sub_zero]
    have y : b ∉ keys F := by
      intro m
      exact h (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp m)))
    rw [response,LinearMap.add_apply,LinearMap.comp_apply,w,ih y,add_zero,contribution,
      LinearMap.smul_apply]
    change _ • (cell b [] (indexOf B,[])) = _
    rw [v,smul_zero]

theorem made (j : packet φ U k r (ledger U k r) s) :
    confirms k r U s.1 (weights s.2) := by
  intro e m a
  apply φ.injective
  rw [amount_map,target_map]
  have z := j.1.2.2 _ m a
  rw [read_neighbors] at z
  simpa only [read_weights] using z

theorem delivered (k r x : ℕ) :
    confirms k r (stock k x) (throughHeight k r x).1
      (weights (throughHeight k r x).2) := by
  let R := FieldAt k
  let _ : NeZero (period (stock k x) : R) := ⟨permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period (stock k x))
  exact made (certified k r x (algebraMap R _) η)

theorem measured (a : List Index) (s : State R) (r : ℕ) :
    (scan r s a).2.length ≤ s.2.length + a.length := by
  induction a generalizing s with
  | nil => simp [scan]
  | cons e a ih =>
    have h : (visit r s e).2.length ≤ s.2.length + 1 := by
      unfold visit
      split
      · dsimp only
        split
        · split <;> simp
        simp
      simp
    rw [scan,List.foldl_cons,List.length_cons]
    refine le_trans (ih (visit r s e)) ?_
    omega

theorem sparse (k r x : ℕ) :
    (keys (throughHeight k r x).2).card ≤ (ledger (stock k x) k r).card := by
  have g : (queue k r x).Nodup := (no_retreat k r x).imp (fun h => h.1)
  have f : (queue k r x).toFinset = ledger (stock k x) k r := by
    ext e
    rw [List.mem_toFinset,arrived]
  rw [←f,List.toFinset_card_of_nodup g,keys]
  refine le_trans (List.toFinset_card_le _) ?_
  rw [List.length_map]
  exact (measured (queue k r x) (start (FieldAt k)) r).trans (by simp [start])

end Erdos1189.Sweep
