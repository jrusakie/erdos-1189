import Erdos1189.SweepPair
/-! Read back sparse elimination as a sequence of linear maps. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

variable [DecidableEq R] {F : List (Raw R)} {B : Raw R} {φ : R →+* K}

def input (R : Type) [Field R] (r : ℕ) (e : Index) := Modular.castUnit R (row r e)

def testRow (r : ℕ) (F : List (Raw R)) (e : Index) := Row.residual F (input R r e)

noncomputable section

def eraseRow (φ : R →+* K) (B : Raw R) : Vector K →ₗ[K] Vector K where
  toFun := Span.residual φ B
  map_add' := residual_add φ B
  map_smul' t x := residual_scale φ B x t

def action (φ : R →+* K) : List (Raw R) → Vector K →ₗ[K] Vector K
  | [] => LinearMap.id
  | B::F => (action φ F).comp (eraseRow φ B)

theorem action_next (φ : R →+* K) (F : List (Raw R)) (B : Raw R) :
    action φ (F ++ [B]) = (eraseRow φ B).comp (action φ F) := by
  induction F with
  | nil => rfl
  | cons c F ih => rw [List.cons_append,action,ih,action]; rfl

theorem action_cast (φ : R →+* K) (F : List (Raw R)) (B : Raw R) :
    readOver φ Unit (Row.residual F B) = action φ F (readOver φ Unit B) := by
  induction F generalizing B with
  | nil => rfl
  | cons c F ih =>
    rw [Row.residual,ih,action,LinearMap.comp_apply,←residual_parse]
    rfl

theorem read_row (φ : R →+* K) (r : ℕ) (F : List (Raw R)) (e : Index) :
    readOver φ Unit (testRow r F e) = action φ F (vector K r e) := by
  rw [testRow,action_cast,input,Modular.read_unit φ Unit row_ones]
  rfl

theorem test_zero (φ : R →+* K) :
    locate (testRow r F e) = none ↔ action φ F (vector K r e) = 0 := by
  rw [locate_none φ Unit,read_row]

theorem test_index (φ : R →+* K) (q : locate (testRow r F e) ≠ none) :
    action φ F (vector K r e) (indexOf (testRow r F e),[]) ≠ 0 := by
  have v := mt (locate_none φ Unit).mpr q
  rw [←read_row,at_key]
  exact (map_ne_zero φ).mpr (index_nonzero φ v)

theorem test_kill (φ : R →+* K) (r : ℕ) (F : List (Raw R)) (e : Index) :
    action φ (F ++ [testRow r F e]) (vector K r e) = 0 := by
  rw [action_next,LinearMap.comp_apply,←read_row]
  exact residual_base φ Unit _

theorem ignored (l : Reader K) (g : l (readOver φ Unit B) = 0) (x : Vector K) :
    l (eraseRow φ B x) = l x := by
  change l (Span.residual φ B x) = l x
  rw [Span.residual,map_sub,map_smul,g,smul_zero,sub_zero]

end

end Erdos1189.Sweep
