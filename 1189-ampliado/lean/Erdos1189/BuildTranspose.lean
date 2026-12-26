import Erdos1189.BuildDot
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

/-! Adjointness of the sitewise sweeps, with the two distinct
rectangles of admissible letters. -/

def before (u : List ℕ) (k : ℕ) (e : Index) :=
  opts (fun i => stepBack k (e i)) u

theorem mem_before (d : u.Nodup) (m : e ∈ boxAt u (k+1)) :
    b ∈ before u k e ↔ b ∈ boxAt u k ∧ e ∈ after u b := by
  have v := ((mem_boxAt d).mp m).1
  rw [before,back_iff d v,mem_neighbors]
  constructor
  · intro y
    have q := (mem_boxAt (e:=b) (r:=k) d).mpr ⟨(Finsupp.support_mono
      (show b ≤ e from fun i => (y i).2.1)).trans v,fun i => (y i).1⟩
    exact ⟨q,(mem_after d q).mpr ⟨m,y⟩⟩
  exact fun h => ((mem_after d h.1).mp h.2).2

theorem fwd_sum (d : u.Nodup) (m : b ∈ boxAt u k) (X : Device) (S : Mask) :
    value (forward X) u S b =
    ∑ e ∈ boxAt u (k+1), if e ∈ after u b then value X u S e else 0 := by
  have a : (boxAt u (k+1)).filter (· ∈ after u b) = after u b := by
    ext e
    rw [mem_filter]
    exact and_iff_right_of_imp fun t => ((mem_after d m).mp t).1
  rw [forward_score d,←sum_filter,a]

theorem back_sum (d : u.Nodup) (m : e ∈ boxAt u (k+1)) (Y : Device) (S : Mask) :
    value (backward k Y) u S e =
    ∑ b ∈ boxAt u k, if e ∈ after u b then value Y u S b else 0 := by
  have a : (boxAt u k).filter (fun b => e ∈ after u b) = before u k e := by
    ext b
    rw [mem_filter,mem_before d m]
  rw [←sum_filter,a,value,backward,fold_score _ _ _ _ d]
  rfl

theorem duality (d : u.Nodup) (k : ℕ) (S : Mask) (X Y : Device) :
    ∑ e ∈ boxAt u (k+1), value X u S e * value (backward k Y) u S e =
    ∑ b ∈ boxAt u k, value (forward X) u S b * value Y u S b := by
  refine Eq.trans (sum_congr rfl fun e m => ?_)
    (Eq.trans (sum_comm (s:=boxAt u (k+1)) (t:=boxAt u k)
      (f:=fun e b => if e ∈ after u b then value X u S e * value Y u S b else 0))
      (sum_congr rfl fun b m => ?_))
  · simp only [back_sum d m,mul_sum,mul_ite,mul_zero]
  simp only [fwd_sum d m,sum_mul,ite_mul,zero_mul]

theorem fwd_mix (d : u.Nodup) (X Y : Device) (t : ℚ) (S : Mask) (b : Index) :
    value (forward (mix X t Y)) u S b =
      value (forward X) u S b + t * value (forward Y) u S b := by
  simp only [forward_score d,mix_value d,mul_sum,sum_add_distrib]

theorem back_mix (d : u.Nodup) (X Y : Device) (t : ℚ) (S : Mask) (e : Index) (k : ℕ) :
    value (backward k (forward (mix X t Y))) u S e =
      value (backward k (forward X)) u S e + t * value (backward k (forward Y)) u S e := by
  have f (M : Device) : value (backward k M) u S e =
      ∑ b ∈ before u k e, value M u S b := by
    rw [value,backward,fold_score _ _ _ _ d]
    rfl
  simp only [f,fwd_mix d,mul_sum,sum_add_distrib]

end
end Erdos1189.Synthesis
