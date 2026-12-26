import Erdos1189.BuildKernel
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

/-! Write a complete certificate from the two projections. -/

def liftBy (M : Readout) (X : Device) :=
  times (reletter M (fun _ a => a.1)) X

def normalized (u : List ℕ) (R : Device) := divide u (constantAt R) (fixed 1)

def agreeAt (U T : Mask) (R : Device) (B : Readout) (j : ℕ) :=
  liftBy B (times (times (layer U (T.erase j)) (fixed (scale U T j)⁻¹)) R)

def debitAt (V : Device) (Z : Readout) := liftBy Z (forward V)

def balanceAt (U T : Mask) (V : Device) (Z : Readout) (j : ℕ) :=
  liftBy Z (times (layer U T) (times (layer U (T.erase j)) V))

def record (u : List ℕ) (k : ℕ) (R V : Device) : Bundle :=
  let Z := normalized u R
  ⟨agreeAt u.toFinset (levels k k) R Z.2,debitAt V Z.1,balanceAt u.toFinset (levels k k) V Z.1⟩

def make (u : List ℕ) (k : ℕ) : Bundle := record u k (result u k).1 (result u k).2

theorem lift_value (u : List ℕ) (M : Readout) (X : Device) (S : Mask) (e : Index) :
    value (liftBy M X) u S e = score M u (bits S) * value X u S e := by
  rw [value,liftBy,times_score,reletter_score]
  rfl

theorem normalized_at (d : u.Nodup) (s : S ⊆ u.toFinset) (R : Device) :
    1 = score (normalized u R).1 u (bits S) +
        value R u S 0 * score (normalized u R).2 u (bits S) ∧
    value R u S 0 * score (normalized u R).1 u (bits S) = 0 := by
  simpa only [normalized,fixed_score d,constantAt_score] using
    divided d s (constantAt R) (fixed 1)

theorem yes_value (d : u.Nodup) (t : e.support ⊆ u.toFinset) (S T : Mask)
    (R : Device) (B : Readout) (j : ℕ) :
    value (agreeAt u.toFinset T R B j) u S e =
      score B u (bits S) * (defect u.toFinset (T.erase j) e / scale u.toFinset T j *
        value R u S e) := by
  rw [agreeAt,lift_value,value,times_score,times_score,fixed_score d,←value,layer_value d t,
    div_eq_mul_inv,value]

theorem adjust_value (d : u.Nodup) (t : e.support ⊆ u.toFinset) (S T : Mask)
    (V : Device) (Z : Readout) (j : ℕ) :
    value (balanceAt u.toFinset T V Z j) u S e =
      score Z u (bits S) * (defect u.toFinset T e *
        (defect u.toFinset (T.erase j) e * value V u S e)) := by
  rw [balanceAt,lift_value,value,times_score,times_score,←value,layer_value d t,←value,
    layer_value d t,value]

theorem back_value (d : u.Nodup) (m : e ∈ boxAt u (k+1)) (S : Mask)
    (V : Device) (Z : Readout) :
    amountDue k (value (debitAt V Z) u S) e =
      score Z u (bits S) * value (backward k (forward V)) u S e := by
  rw [←backward_score d ((mem_boxAt d).mp m).1,back_sum d m,back_sum d m,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [debitAt,lift_value,mul_ite,mul_zero]

end
end Erdos1189.Synthesis
