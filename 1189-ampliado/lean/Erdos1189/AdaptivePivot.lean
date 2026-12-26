import Erdos1189.AdaptivePatch
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Add exactly one violated constraint to a local echelon form. -/
variable [DecidableEq R] {w : Index → R} {F : List (Raw R × R)}
    {φ : R →+* K}

def source (R : Type) [Field R] (r : ℕ) (e : Index) := Modular.castUnit R (localRow r e)

def reduce (r : ℕ) (F : List (Raw R × R)) (e : Index) :=
  Row.residual (bare F) (source R r e)

def label (r : ℕ) (w : Index → R) (F : List (Raw R × R)) (e : Index) :=
  shortfall r w e - predict F (source R r e)

def pivot (r : ℕ) (w : Index → R) (F : List (Raw R × R)) (e : Index) :=
  F ++ [(reduce r F e,label r w F e)]

omit [DecidableEq R] in
theorem sources (φ : R →+* K) (r : ℕ) (e : Index) :
    readOver φ Unit (source R r e) = line K r e := by
  rw [source,Modular.read_unit φ Unit ones]
  rfl

theorem reduced (φ : R →+* K) (r : ℕ) (F : List (Raw R × R)) (e : Index) :
    readOver φ Unit (reduce r F e) = action φ (bare F) (line K r e) := by
  rw [reduce,action_cast,sources]

theorem killed (φ : R →+* K) :
    locate (reduce r F e) = none ↔ action φ (bare F) (line K r e) = 0 := by
  rw [locate_none φ Unit,reduced]

theorem accurate (φ : R →+* K) (w : Index → R) (s : locate (reduce r F e) ≠ none) :
    response φ (pivot r w F e) (line K r e) = φ (shortfall r w e) := by
  have v := mt (locate_none φ Unit).mpr s
  have t := map_ne_zero φ |>.mpr (index_nonzero φ v)
  rw [pivot,response_more,←reduced,Sweep.contribution,LinearMap.smul_apply,smul_eq_mul]
  change response φ F _ + _ * (readOver φ Unit _ (indexOf (reduce r F e),[])) = _
  rw [Span.at_key,div_mul_cancel₀ _ t,label,map_sub,prediction,sources,add_sub_cancel]

theorem extension (r : ℕ) (w : Index → R) (F : List (Raw R × R)) (e : Index) :
    bare (pivot r w F e) = bare F ++ [reduce r F e] := by simp [pivot,bare]

theorem now_fixed (φ : R →+* K) (r : ℕ) (w : Index → R) (F : List (Raw R × R)) (e : Index) :
    action φ (bare (pivot r w F e)) (line K r e) = 0 := by
  rw [extension,action_next,LinearMap.comp_apply,←reduced]
  exact residual_base φ Unit _

end Erdos1189.Adaptive
