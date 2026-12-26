import Erdos1189.CrossLaw
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}

/-! Each pivot adds one outer product. The residual row on a column
equals the original row on the residual column. -/

abbrev Frame (R : Type) := List (Raw R × Raw R)
variable [DecidableEq R] {G : Frame R}

def rowAt (r : ℕ) (e : Index) : Frame R → Raw R
  | [] => [(e,1)]
  | (A,B)::G => deduct (rowAt r e G) (byCol r e B) A

def colAt (r : ℕ) (b : Index) : Frame R → Raw R
  | [] => [(b,1)]
  | (A,B)::G => deduct (colAt r b G) (byRow r b A) B

theorem row_sub (r : ℕ) (b : Index) (A B : Raw R) (z : R) :
    byRow r b (deduct A z B) = byRow r b A - z * byRow r b B := dot_deduct ..

theorem col_sub (r : ℕ) (e : Index) (A B : Raw R) (z : R) :
    byCol r e (deduct A z B) = byCol r e A - z * byCol r e B := dot_deduct ..

theorem agree (r : ℕ) (e b : Index) (G : Frame R) :
    byRow r b (rowAt r e G) = byCol r e (colAt r b G) := by
  induction G with
  | nil => simp [byRow,byCol,rowAt,colAt,dot_one]
  | cons u G ih =>
    rcases u with ⟨A,B⟩
    rw [rowAt,colAt,row_sub,col_sub,ih,mul_comm]

def located (H J : Finset Index) (G : Frame R) :=
  ∀ p ∈ G, confined (· ∈ H) p.1 ∧ confined (· ∈ J) p.2

variable {J : Finset Index}

theorem row_keys (t : located H J G) (r : ℕ) (e : Index) :
    confined (· ∈ insert e H) (rowAt r e G) := by
  induction G with
  | nil => exact basic (mem_insert_self ..)
  | cons u G ih =>
    rcases u with ⟨A,B⟩
    exact inherits (ih fun _ m => t _ (List.mem_cons_of_mem _ m))
      (fun i a => mem_insert_of_mem ((t _ List.mem_cons_self).1 i a)) _

theorem col_keys (t : located H J G) (r : ℕ) (b : Index) :
    confined (· ∈ insert b J) (colAt r b G) := by
  induction G with
  | nil => exact basic (mem_insert_self ..)
  | cons u G ih =>
    rcases u with ⟨A,B⟩
    exact inherits (ih fun _ m => t _ (List.mem_cons_of_mem _ m))
      (fun i a => mem_insert_of_mem ((t _ List.mem_cons_self).2 i a)) _

theorem lead (t : located H J G) (h : e ∉ H) (r : ℕ) :
    weight (rowAt r e G) e = 1 := by
  induction G with
  | nil => simp [rowAt,Adaptive.weight,amount]
  | cons u G ih =>
    rcases u with ⟨A,B⟩
    have q : weight A e = 0 :=
      Classical.byContradiction (fun g => h (on_key (t _ List.mem_cons_self).1 g))
    rw [rowAt,weight_deduct,q,mul_zero,sub_zero]
    exact ih fun _ m => t _ (List.mem_cons_of_mem _ m)

end Erdos1189.Cross
