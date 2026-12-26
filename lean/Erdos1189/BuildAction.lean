import Erdos1189.BuildLevels
import Erdos1189.BuildTranspose
import Erdos1189.BuildDiagonal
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

/-! Add penalties to the unrestricted Gram operator. They act by
multiplication on the two-letter programs. -/

def penalty (U T S : Mask) (e : Index) := (if e.support ⊆ S then (0 : ℚ) else 1) +
  defect U T e ^ 2

def cost (U T : Mask) : Device :=
  plus (plus (fixed 1) (minus fit)) (times (layer U T) (layer U T))

def act (u : List ℕ) (k : ℕ) (X : Device) :=
  plus (times (cost u.toFinset (levels k k)) X) (backward k (forward X))

def whole (u : List ℕ) (k : ℕ) : Scheme Device :=
  ⟨fixed 0,mix,act u k,inner u (k+1)⟩

def result (u : List ℕ) (k : ℕ) :=
  (whole u k).project (2^u.length * (k+2)^u.length) pin

theorem cost_value (d : u.Nodup) (t : e.support ⊆ u.toFinset) (S T : Mask) :
    value (cost u.toFinset T) u S e = penalty u.toFinset T S e := by
  rw [value,cost,plus_score,plus_score,fixed_score d,minus_score,←value,fit_score t,
    times_score,←value,layer_value d t,penalty,pow_two]
  split <;> simp

theorem action (d : u.Nodup) (t : e.support ⊆ u.toFinset) (k : ℕ) (S : Mask) (X : Device) :
    value (act u k X) u S e = penalty u.toFinset (levels k k) S e * value X u S e +
      value (backward k (forward X)) u S e := by
  rw [value,act,plus_score,times_score,←value,cost_value d t]
  rfl

theorem start_value (d : u.Nodup) (m : e ∈ boxAt u (k+1)) (S : Mask) :
    value (act u k (fixed 0)) u S e = 0 := by
  rw [action d ((mem_boxAt d).mp m).1,back_sum d m]
  simp only [forward_score d]
  simp [value,fixed_score d]

theorem act_mix (d : u.Nodup) (t : e.support ⊆ u.toFinset) (k : ℕ) (S : Mask)
    (X Y : Device) (a : ℚ) :
    value (act u k (mix X a Y)) u S e =
      value (act u k X) u S e + a * value (act u k Y) u S e := by
  simp only [action d t,mix_value d,back_mix d]
  ring

def form (u : List ℕ) (k : ℕ) (S : Mask) (X Y : Device) :=
  ∑ e ∈ boxAt u (k+1), value X u S e * value Y u S e

theorem form_flip (u : List ℕ) (k : ℕ) (S : Mask) (X Y : Device) :
    form u k S X Y = form u k S Y X :=
  sum_congr rfl fun _ _ => mul_comm ..

theorem expand (d : u.Nodup) (k : ℕ) (S : Mask) (X Y : Device) :
    form u k S X (act u k Y) =
      (∑ e ∈ boxAt u (k+1), penalty u.toFinset (levels k k) S e *
        value X u S e * value Y u S e) +
      (∑ b ∈ boxAt u k, value (forward X) u S b * value (forward Y) u S b) := by
  rw [←duality d,←sum_add_distrib]
  apply sum_congr rfl
  intro e m
  rw [action d ((mem_boxAt d).mp m).1]
  ring

theorem commute (d : u.Nodup) (k : ℕ) (S : Mask) (X Y : Device) :
    form u k S X (act u k Y) = form u k S (act u k X) Y := by
  rw [form_flip _ _ _ _ Y,expand d,expand d]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => mul_right_comm ..)
    (sum_congr rfl fun _ _ => mul_comm ..)

end
end Erdos1189.Synthesis
