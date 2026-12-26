import Erdos1189.BuildWrite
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

/-! Each test of the verifier follows from the construction. -/

theorem combined (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : decomposition u k S R V) (m : e ∈ boxAt u (k+1)) :
    signal S k (fun j => value ((record u k R V).yes j) u S) e =
    score (normalized u R).2 u (bits S) * value R u S e := by
  rw [signal]
  split
  · simp only [record,yes_value d ((mem_boxAt d).mp m).1,←mul_sum,
      normalize v (zero_weight d p m)]
  next a =>
    have z : value R u S e = 0 := by
      by_contra n
      exact a (compatible d p m n).1
    rw [z,mul_zero]

theorem paid_up (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (p : decomposition u k S R V)
    (m : e ∈ boxAt u (k+1)) (t : e.support ⊆ S) :
    debt k (value ((record u k R V).no) u S)
        (signal S k (fun j => value ((record u k R V).yes j) u S) 0) e =
    score (normalized u R).1 u (bits S) * defect u.toFinset (levels k k) e ^ 2 *
      value V u S e := by
  have n := normalized_at d s R
  rw [debt,combined d v p (origin d _),←settle d p m t n.2,pin_score (t.trans s)]
  simp only [record,back_value d m]
  split
  · rw [one_mul]
    linear_combination n.1
  rw [zero_mul]

theorem records (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (p : decomposition u k S R V) :
    matchAt u S k k (record u k R V) := by
  refine ⟨⟨fun j n e m t => ?_,fun b y => ?_⟩,fun j n e m t => ?_⟩
  · simp only [record,yes_value d (t.trans s),div_eq_mul_inv]
    have z := zero_weight d p m
    rw [←split_defect _ n] at z
    calc
      _ = score (normalized u R).2 u (bits S) * (scale u.toFinset (levels k k) j)⁻¹ *
        (error u.toFinset j e * defect u.toFinset ((levels k k).erase j) e * value R u S e) := by ring
      _ = 0 := by rw [z,mul_zero]
  · have z := (vanishes d p).2 b y
    rw [forward_score d] at z
    refine (sum_congr rfl fun e a => combined d v p ((mem_after d y).mp a).1).trans ?_
    rw [←mul_sum,z,mul_zero]
  rw [paid_up d v s p m t]
  simp only [record,adjust_value d (t.trans s)]
  rw [pow_two]
  nth_rw 1 [←split_defect u.toFinset n]
  ring

theorem satisfies (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i) (k : ℕ) :
    tests u k k (make u k) :=
  (tests_iff d).mpr (fun _ s _ => records d v s (split d s k))

def remove (u : List ℕ) (k : ℕ) := fix u (answer k (make u k))

theorem builds (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i) (k : ℕ) :
    verified u k k (make u k) (remove u k) :=
  ⟨satisfies d v k,safe_fix d k _⟩

end
end Erdos1189.Synthesis
