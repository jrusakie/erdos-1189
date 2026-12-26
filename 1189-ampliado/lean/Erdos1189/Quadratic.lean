import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! An integral-free form of the fractional envelope. The quantity
bid is twice the area for the best order of the supplied complete items.
K denotes the full time horizon, and not necessarily the total weight. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {A B : Finset I} {w r : I → ℝ} {K a b e : ℝ} {i j : I}

def mass (A : Finset I) (w r : I → ℝ) := ∑ i ∈ A, w i * r i

def cross (A B : Finset I) (w r : I → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ B, w i * w j * max (r i) (r j)

def bid (K : ℝ) (A : Finset I) (w r : I → ℝ) :=
  cross A A w r + 2 * (K - ∑ i ∈ A, w i) * mass A w r

theorem cross_comm (A B : Finset I) (w r : I → ℝ) :
    cross A B w r = cross B A w r := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (w i),max_comm]

theorem cross_insert (z : i ∉ A) (B : Finset I) (w r : I → ℝ) :
    cross (insert i A) B w r =
    (∑ j ∈ B, w i * w j * max (r i) (r j)) + cross A B w r := by
  exact sum_insert z

theorem cross_step (z : i ∉ A) (w r : I → ℝ) :
    cross (insert i A) (insert i A) w r =
      cross A A w r + w i * w i * r i + 2 * ∑ j ∈ A, w i * w j * max (r i) (r j) := by
  rw [cross_insert z,sum_insert z,cross_comm A,cross_insert z,max_self]
  ring

theorem bid_step (z : i ∉ A) (K : ℝ) (w r : I → ℝ) :
    bid K (insert i A) w r =
      bid K A w r + (w i + 2 * (K - ∑ j ∈ insert i A, w j)) * (w i * r i) +
        2 * ∑ j ∈ A, w i * w j * (max (r i) (r j) - r j) := by
  have eq : ∑ j ∈ A, w i * w j * (max (r i) (r j) - r j) =
      (∑ j ∈ A, w i * w j * max (r i) (r j)) - w i * mass A w r := by
    rw [mass,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  unfold bid
  rw [eq,cross_step z,sum_insert z,mass,mass,sum_insert z]
  ring

theorem up {P : Finset I → Prop} (s : A ⊆ B)
    (base : P A) (step : ∀ (i : I) (D : Finset I), A ⊆ D → i ∉ D → P D → P (insert i D)) :
    P B := by
  suffices h : ∀ E : Finset I, P (A ∪ E) by simpa only [union_eq_right.mpr s] using h B
  intro E
  induction E using Finset.induction_on with
  | empty => simpa
  | @insert i E z ih =>
    rw [union_insert]
    by_cases q : i ∈ A ∪ E
    · rwa [insert_eq_of_mem q]
    exact step _ _ subset_union_left q ih

theorem bid_mono (s : A ⊆ B) (h : ∀ i ∈ B, 0 ≤ w i) (u : ∀ i ∈ B, 0 ≤ r i)
    (t : ∑ i ∈ B, w i ≤ K) : bid K A w r ≤ bid K B w r := by
  revert h u t
  refine up (P:=fun D => (∀ i ∈ D, 0 ≤ w i) → (∀ i ∈ D, 0 ≤ r i) →
    ∑ i ∈ D, w i ≤ K → bid K A w r ≤ bid K D w r) s (fun _ _ _ => le_rfl) ?_
  · intro i B m z ih h u t
    rw [bid_step z]
    have w0 := h i (mem_insert_self _ _)
    have r0 := u i (mem_insert_self _ _)
    have l := ih (fun j a => h _ (mem_insert_of_mem a)) (fun j a => u _ (mem_insert_of_mem a))
      ((sum_le_sum_of_subset_of_nonneg (subset_insert i B) (fun j a _ => h j a)).trans t)
    refine l.trans ((le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right ?_))
    · have := sub_nonneg.mpr t
      positivity
    · exact mul_nonneg (by norm_num) (sum_nonneg fun j b =>
        mul_nonneg (mul_nonneg w0 (h j (mem_insert_of_mem b)))
          (sub_nonneg.mpr (le_max_right _ _)))

theorem bid_zero (z : i ∉ A) (y : r i = 0) (u : ∀ j ∈ A, 0 ≤ r j) (K : ℝ) (w : I → ℝ) :
    bid K (insert i A) w r = bid K A w r := by
  have b : ∑ j ∈ A, w i * w j * (max (r i) (r j) - r j) = 0 := by
    refine sum_eq_zero fun j m => ?_
    rw [y,max_eq_right (u j m),sub_self,mul_zero]
  rw [bid_step z,b,y]
  ring

end
end Erdos1189.Refined
