import Erdos1189.BuildDot
import Mathlib.Algebra.Polynomial.BigOperators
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

/-! Evaluate any polynomial of a sum at width one plus its degree.
The alphabet is not enlarged to a period. -/

variable {α : Type}

def moment (N : ℕ) (p : Polynomial ℚ) (w : ℕ → α → ℚ) : Machine ℚ α where
  state := Fin N
  first j := p.coeff j.val
  turn i a := Matrix.of fun j b =>
    (w i a)^(j.val-b.val) * (Nat.choose j.val b.val : ℚ)
  last j := (0 : ℚ)^j.val

theorem row_sum (x y : ℚ) (j : Fin n) :
    ∑ b : Fin n, y^(j.val-b.val) * (Nat.choose j.val b.val : ℚ) * x^b.val =
      (x+y)^j.val := by
  let f (b : ℕ) := y^(j.val-b) * (Nat.choose j.val b : ℚ) * x^b
  refine (Fin.sum_univ_eq_sum_range f n).trans ?_
  rw [add_pow,←sum_subset (range_mono (Nat.succ_le_of_lt j.isLt)) (f:=f)]
  · exact sum_congr rfl fun _ _ => by unfold f; ring
  intro i _ z
  have t := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun b => z (mem_range.mpr b)))
  simp [f,Nat.choose_eq_zero_of_lt t]

theorem moment_read (d : u.Nodup) (p : Polynomial ℚ) (w : ℕ → α → ℚ)
    (a : ℕ → α) (j : Fin n) :
    Register.read (moment n p w) a u j = (∑ i ∈ u.toFinset, w i (a i))^j.val := by
  induction u generalizing j with
  | nil => simp [Register.read,moment]
  | cons i u ih =>
    obtain ⟨z,t⟩ := List.nodup_cons.mp d
    change (∑ b : Fin n, w i (a i)^(j.val-b.val) * (Nat.choose j.val b.val : ℚ) *
      Register.read (moment n p w) a u b) = _
    rw [List.toFinset_cons,sum_insert
      (by simpa using z),add_comm]
    refine Eq.trans (sum_congr rfl ?_) (row_sum _ _ j)
    intro k _
    exact congrArg (_ * ·) (ih t k)

theorem moment_score (d : u.Nodup) (p : Polynomial ℚ) (v : p.natDegree < n)
    (w : ℕ → α → ℚ) (a : ℕ → α) :
    score (moment n p w) u a = p.eval (∑ i ∈ u.toFinset, w i (a i)) := by
  rw [score,dotProduct,Polynomial.eval_eq_sum_range' v,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro j _
  exact congrArg (p.coeff j.val * ·) (moment_read d p w a j)

theorem moment_width (p : Polynomial ℚ) (w : ℕ → α → ℚ) (n : ℕ) :
    width (moment n p w) = n := Fintype.card_fin _

end
end Erdos1189.Synthesis
