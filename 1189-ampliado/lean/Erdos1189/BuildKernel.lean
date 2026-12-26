import Erdos1189.BuildSplit
namespace Erdos1189.Synthesis
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape Erdos1189.Indicator Erdos1189.Krylov
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register
variable {X Y V R : Device} {P₀ Q₀ : Readout}

/-! Each block has a sum of squares. Its individual terms vanish. -/

theorem nonnegative (U T S : Mask) (e : Index) : 0 ≤ penalty U T S e := by
  apply add_nonneg _ (sq_nonneg _)
  split <;> norm_num

theorem vanishes (d : u.Nodup) (p : decomposition u k S R V) :
    (∀ e ∈ boxAt u (k+1), penalty u.toFinset (levels k k) S e = 0 ∨ value R u S e = 0) ∧
    ∀ b ∈ boxAt u k, value (forward R) u S b = 0 := by
  have n (e : Index) (_ : e ∈ boxAt u (k+1)) :
      0 ≤ penalty u.toFinset (levels k k) S e * value R u S e * value R u S e :=
    by rw [mul_assoc]; exact mul_nonneg (nonnegative ..) (mul_self_nonneg _)
  have f (i : Index) (_ : i ∈ boxAt u k) := mul_self_nonneg (value (forward R) u S i)
  have v := annihilates p R
  rw [expand d] at v
  obtain ⟨a,y⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg n) (sum_nonneg f)).mp v
  refine ⟨fun e m => ?_,fun b m => mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg f).mp y b m)⟩
  have h := (sum_eq_zero_iff_of_nonneg n).mp a e m
  rw [mul_assoc,mul_eq_zero,mul_self_eq_zero] at h
  exact h

theorem compatible (d : u.Nodup) (p : decomposition u k S R V) (m : e ∈ boxAt u (k+1))
    (h : value R u S e ≠ 0) : e.support ⊆ S ∧ defect u.toFinset (levels k k) e = 0 := by
  have f := ((vanishes d p).1 e m).resolve_right h
  unfold penalty at f
  split at f
  next y =>
    rw [zero_add,sq_eq_zero_iff] at f
    exact ⟨y,f⟩
  have := sq_nonneg (defect u.toFinset (levels k k) e)
  linarith

theorem zero_weight (d : u.Nodup) (p : decomposition u k S R V) (m : e ∈ boxAt u (k+1)) :
    defect u.toFinset (levels k k) e * value R u S e = 0 := by
  by_cases a : value R u S e = 0
  · rw [a,mul_zero]
  rw [(compatible d p m a).2,zero_mul]

theorem settle (d : u.Nodup) (p : decomposition u k S R V) (m : e ∈ boxAt u (k+1))
    (w : e.support ⊆ S) (q : value R u S 0 * a = 0) :
    value pin u S e * a - a * value (backward k (forward V)) u S e =
      a * defect u.toFinset (levels k k) e ^ 2 * value V u S e := by
  have y := no_mass d p q m
  rw [p.1 e m,action d ((mem_boxAt d).mp m).1,penalty,ite_eq_left w,zero_add]
  linear_combination y

end
end Erdos1189.Synthesis
