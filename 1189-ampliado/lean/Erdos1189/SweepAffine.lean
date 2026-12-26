import Erdos1189.SweepPivot
/-! Carry the origin column as a right-hand side. A homogeneous row
dependency alone need not signal a cover at a shallow depth. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

variable [DecidableEq R] {F : List (Raw R × R)} {B : Raw R} {φ : R →+* K}

def target (R : Type) [Field R] (e : Index) : R := if e = 0 then 1 else 0

def bare (F : List (Raw R × R)) := F.map Prod.fst

def predict : List (Raw R × R) → Raw R → R
  | [],_ => 0
  | (B,t)::F,C => (amount (indexOf B) C / amount (indexOf B) B)*t + predict F (cancel B C)

def tag (r : ℕ) (F : List (Raw R × R)) (e : Index) : R := target R e - predict F (input R r e)
def newPivot (r : ℕ) (F : List (Raw R × R)) (e : Index) : Raw R × R :=
  (testRow r (bare F) e,tag r F e)

noncomputable section

def contribution (φ : R →+* K) (B : Raw R) (t : R) : Reader K :=
  (φ t / φ (amount (indexOf B) B)) • Finsupp.lapply (indexOf B,[])

def response (φ : R →+* K) : List (Raw R × R) → Reader K
  | [] => 0
  | (B,t)::F => contribution φ B t + (response φ F).comp (eraseRow φ B)

theorem prediction (φ : R →+* K) (F : List (Raw R × R)) (C : Raw R) :
    φ (predict F C) = response φ F (readOver φ Unit C) := by
  induction F generalizing C with
  | nil => simp [predict,response]
  | cons u F ih =>
    rcases u with ⟨B,t⟩
    rw [predict,response,map_add,map_mul,map_div₀,ih,←residual_parse,
      LinearMap.add_apply,LinearMap.comp_apply,contribution,LinearMap.smul_apply,smul_eq_mul]
    change _ = _ * (readOver φ Unit C (indexOf B,[])) + response φ F (Span.residual φ B _)
    rw [at_key]
    congr 1
    ring

theorem tag_read (φ : R →+* K) (F : List (Raw R × R)) (r : ℕ) (e : Index) :
    φ (tag r F e) = target K e - response φ F (vector K r e) := by
  rw [tag,map_sub,prediction,input,Modular.read_unit φ Unit row_ones]
  simp [target,vector,apply_ite φ]

theorem response_more (φ : R →+* K) (F : List (Raw R × R)) (B : Raw R) (t : R)
    (x : Vector K) :
    response φ (F ++ [(B,t)]) x =
      response φ F x + contribution φ B t (action φ (bare F) x) := by
  induction F generalizing x with
  | nil => simp [response,action,bare]
  | cons z F ih =>
    rcases z with ⟨c,u⟩
    rw [List.cons_append,response,response,LinearMap.add_apply,
      LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,ih,←add_assoc]
    rfl

theorem exact_tag (φ : R →+* K) (h : locate (testRow r (bare F) e) ≠ none) :
    response φ (F ++ [newPivot r F e]) (vector K r e) = target K e := by
  have v := test_index φ h
  rw [←read_row,at_key] at v
  rw [newPivot,response_more,←read_row,contribution,LinearMap.smul_apply,smul_eq_mul]
  change response φ F _ + _ * (readOver φ Unit _ (indexOf (testRow r (bare F) e),[])) = _
  rw [at_key,div_mul_cancel₀ _ v,tag_read]
  abel

theorem bare_append (F : List (Raw R × R)) (r : ℕ) (e : Index) :
    bare (F ++ [newPivot r F e]) = bare F ++ [testRow r (bare F) e] := by
  rw [bare,List.map_append]
  rfl

end

end Erdos1189.Sweep
