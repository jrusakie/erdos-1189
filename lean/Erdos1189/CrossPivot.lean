import Erdos1189.CrossProjection
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! Update the residual operator by a rank-one term normalized at
the crossing of a newly selected row and a newly selected column. -/

def valAt (r : ℕ) (G : Frame R) (e b : Index) := byRow r b (rowAt r e G)

def direction (r : ℕ) (G : Frame R) (e b : Index) :=
  deduct [] (-(valAt r G e b)⁻¹) (colAt r b G)

def advance (r : ℕ) (G : Frame R) (e b : Index) : Frame R :=
  (rowAt r e G,direction r G e b)::G

def change (r : ℕ) (G : Frame R) (e b : Index) (B : Raw R) :=
  deduct B (byCol r e B - target R e) (direction r G e b)

theorem direction_at (r : ℕ) (G : Frame R) (e b c : Index) :
    byCol r c (direction r G e b) = valAt r G c b / valAt r G e b := by
  rw [direction,col_sub,show byCol r c ([] : Raw R) = 0 from dot_nil _,←agree]
  simp [valAt,div_eq_mul_inv,mul_comm]

theorem advances (r : ℕ) (G : Frame R) (e b c t : Index) :
    valAt r (advance r G e b) c t =
    valAt r G c t - (valAt r G c b / valAt r G e b) * valAt r G e t := by
  rw [valAt,advance,rowAt,row_sub,direction_at]
  rfl

theorem changes (r : ℕ) (G : Frame R) (e b c : Index) (B : Raw R) :
    byCol r c (change r G e b B) =
    byCol r c B - (byCol r e B - target R e) * (valAt r G c b / valAt r G e b) := by
  rw [change,col_sub,direction_at]

theorem pivot_keys (t : located H J G) (r : ℕ) (e b : Index) :
    confined (· ∈ insert b J) (direction r G e b) :=
  inherits (by simp [confined]) (col_keys t r b) _

theorem located_next (t : located H J G) (r : ℕ) (e b : Index) :
    located (insert e H) (insert b J) (advance r G e b) := by
  intro p h
  rcases List.mem_cons.mp h with rfl|a
  · exact ⟨row_keys t r e,pivot_keys t r e b⟩
  exact ⟨fun i m => mem_insert_of_mem ((t p a).1 i m),fun i m => mem_insert_of_mem ((t p a).2 i m)⟩

theorem fixed (q : valAt r G e b ≠ 0) :
    byCol r e (change r G e b B) = target R e := by
  rw [changes,div_self q,mul_one,sub_sub_cancel]

theorem zero_row (q : valAt r G e b ≠ 0) (c : Index) :
    valAt r (advance r G e b) e c = 0 := by
  rw [advances,div_self q,one_mul,sub_self]

theorem zero_column (q : valAt r G e b ≠ 0) (c : Index) :
    valAt r (advance r G e b) c b = 0 := by
  rw [advances,div_mul_cancel₀ _ q,sub_self]

end Erdos1189.Cross
