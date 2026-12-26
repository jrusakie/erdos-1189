import Erdos1189.NumericRank
import Erdos1189.OrbitTrim
import Erdos1189.CubeAll
import Erdos1189.BinValue
/-! Return a smallest winning support by the balanced rank test and row omission. -/
namespace Erdos1189.Span
open Finset
variable {Z : Type} {a : Z → ℕ → ℚ} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {x y w : Chain ℚ Z}
variable {P Q L : Col} {F : List Col}

open Grid Transport

def degrees (F : List Col) (k : ℕ) (D : Mask) :=
  (range (k+1)).filter fun i => Phase.block F D i = false

theorem degrees_eq (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) :
    degrees (Phase.master U k) k S = Scalar.sizes k S := by
  ext i
  rw [degrees,mem_filter,mem_range,Nat.lt_succ_iff,Scalar.size_mem (fun _ m => v _ (s m))]
  apply and_congr_right
  intro t
  rw [←Bool.not_eq_true,Phase.blocks v s t,not_not]

def retrieve (F : List Col) (k : ℕ) (D : Mask) (h : (degrees F k D).Nonempty) :=
  let n := (degrees F k D).min' h
  Scalar.one (fun S => Phase.block F S n = false) D

theorem retrieve_eq (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U)
    (h : (degrees (Phase.master U k) k S).Nonempty) (t : (Scalar.sizes k S).Nonempty) :
    retrieve (Phase.master U k) k S h = Scalar.smallest k S t := by
  have e : (degrees (Phase.master U k) k S).min' h = (Scalar.sizes k S).min' t := by
    simp only [degrees_eq v s]
  unfold retrieve Scalar.smallest
  dsimp only
  rw [e]
  apply Phase.one_on
  intro T y
  have w : (Scalar.sizes k S).min' t ≤ k :=
    ((Scalar.size_mem (fun _ m => v _ (s m))).mp (min'_mem _ _)).1
  apply propext
  rw [←Bool.not_eq_true,Phase.blocks v (y.trans s) w,not_not,Scalar.feasible_iff]
  exact exists_congr fun A => and_congr_right fun q =>
    and_congr_right fun _ => (period_iff (fun _ m => v _ (s m)) (q.trans y)).symm

def winner (F : List Col) (k : ℕ) (D : Mask) : Collection :=
  if h : (degrees F k D).Nonempty then {retrieve F k D h} else ∅

theorem winner_eq (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) :
    winner (Phase.master U k) k S = Transport.batch k S := by
  rw [winner,Transport.batch,Scalar.takeOne]
  split <;> split
  · rw [retrieve_eq v s _ ‹(Scalar.sizes k S).Nonempty›]
  · rename_i h t
    exact (t (by rwa [←degrees_eq v s])).elim
  · rename_i h t
    exact (h (by rwa [degrees_eq v s])).elim
  · rfl

def offered (F : List Col) (k : ℕ) (D : Mask) :=
  Direct.best (D.biUnion fun d => winner F k (upto D d))

theorem offered_eq (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) :
    offered (Phase.master U k) k S = Grid.Stream.bestNow k S := by
  simp only [offered,Grid.Stream.bestNow,Grid.Stream.winner_eq]
  congr 1
  exact biUnion_congr rfl fun d _ => winner_eq v ((filter_subset _ _).trans s)

def query (F : List Col) (k : ℕ) (D : Mask) :=
  if h : (offered F k D).Nonempty then some (readOne (offered F k D) h) else none

theorem query_eq (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) :
    query (Phase.master U k) k S = Grid.Stream.query k S := by
  simp only [query,offered_eq v s,Grid.Stream.query]

end Erdos1189.Span
