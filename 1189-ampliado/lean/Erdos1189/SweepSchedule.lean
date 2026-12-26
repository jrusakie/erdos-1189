import Erdos1189.SweepBirth
/-! Scheduling the arrivals. Each prefix accounts for a complete cutoff. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

def initialRows (k r : ℕ) := order (register (stock k 0) k r)
def incoming (k r x : ℕ) := more (stock k x) (stock k (x+1)) k r

def queue (k r : ℕ) : ℕ → List Index
  | 0 => initialRows k r
  | x+1 => queue k r x ++ incoming k r x

theorem arrived :
    e ∈ queue k r x ↔ e ∈ ledger (stock k x) k r := by
  induction x with
  | zero => rw [queue,initialRows,order,List.mem_mergeSort,register_iff]
  | succ x ih =>
    rw [queue,List.mem_append,ih,incoming,more_iff,
      old_iff (growth k (Nat.le_succ x)) (proper k (x+1))]
    tauto

theorem no_retreat (k r x : ℕ) : (queue k r x).Pairwise before := by
  induction x with
  | zero =>
    rw [queue]
    exact suitable (List.nodup_dedup _)
  | succ x ih =>
    rw [queue,List.pairwise_append]
    refine ⟨ih,fresh_order ..,?_⟩
    intro b m e t
    have q := (entry_iff.mp (arrived.mp m)).1.1
    have g := (more_iff.mp t).2
    exact ⟨fun z => g (z ▸ q),fun h => g (h.1.trans q)⟩

abbrev FieldAt (k : ℕ) := ZMod (characteristic k)

def throughHeight (k r x : ℕ) := scan r (start (FieldAt k)) (queue k r x)

theorem throughHeight_next (k r x : ℕ) :
    throughHeight k r (x+1) = scan r (throughHeight k r x) (incoming k r x) := by
  rw [throughHeight,throughHeight,queue,scan,List.foldl_append]
  rfl

theorem certified (k r x : ℕ) (φ : FieldAt k →+* K)
    (η : IsPrimitiveRoot ξ (period (stock k x))) :
    packet φ (stock k x) k r (ledger (stock k x) k r) (throughHeight k r x) := by
  have t := packet_scan η (proper k x) (packet_empty φ _ k r)
    (no_retreat k r x) (fun _ m => arrived.mp m) (by simp)
  have f : (queue k r x).toFinset = ledger (stock k x) k r := by
    ext e
    rw [List.mem_toFinset,arrived]
  rw [empty_union,f] at t
  exact t

theorem validated (k r x : ℕ) (w : ∀ S ∈ (throughHeight k r x).1, IsCoveringSet S) :
    reports (stock k x) k (throughHeight k r x).1 := by
  let R := FieldAt k
  let _ : NeZero (period (stock k x) : R) := ⟨permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period (stock k x))
  exact early η (proper k x) (certified k r x (algebraMap R _) η)
    (fun _ _ _ _ _ m _ => m) w

theorem all_emissions (k x : ℕ) : reports (stock k x) k (throughHeight k (k+1) x).1 := by
  let R := FieldAt k
  let _ : NeZero (period (stock k x) : R) := ⟨permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period (stock k x))
  exact guaranteed η (proper k x) (certified k (k+1) x (algebraMap R _) η)
    (fun _ _ _ _ _ m _ => m)

end Erdos1189.Sweep
