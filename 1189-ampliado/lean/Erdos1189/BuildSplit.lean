import Erdos1189.BuildAction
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

/-! Coordinate specifications of the output programs. -/

def decomposition (u : List ℕ) (k : ℕ) (S : Mask) (R V : Device) :=
  (∀ e ∈ boxAt u (k+1), value pin u S e = value R u S e + value (act u k V) u S e) ∧
  ∀ e ∈ boxAt u (k+1), value (act u k R) u S e = 0

theorem whole_model (d : u.Nodup) (k : ℕ) :
    Model (whole u k) (onPairs u (k+1)) where
  start p := start_value d (mem_product.mp p.property).2 _
  step X t Y p := mix_value d X t Y _ _
  image X t Y p := act_mix d ((mem_boxAt d).mp (mem_product.mp p.property).2).1 k _ X Y t
  reads := inner_dot d _
  symmetric X Y := by
    simp only [whole,inner_sum d]
    exact sum_congr rfl fun S _ => commute d k S X Y

theorem split (d : u.Nodup) (s : S ⊆ u.toFinset) (k : ℕ) :
    decomposition u k S (result u k).1 (result u k).2 := by
  have t : Fintype.card ↥(u.toFinset.powerset ×ˢ boxAt u (k+1)) ≤
      2^u.length * (k+2)^u.length := by
    rw [Fintype.card_coe,card_product,card_powerset,List.toFinset_card_of_nodup d]
    exact Nat.mul_le_mul_left _ (boxBound ..)
  obtain ⟨p,q⟩ := (whole_model d k).split t pin
  exact ⟨fun e m => p ⟨(S,e),mem_product.mpr ⟨mem_powerset.mpr s,m⟩⟩,
    fun e m => q ⟨(S,e),mem_product.mpr ⟨mem_powerset.mpr s,m⟩⟩⟩

theorem annihilates (p : decomposition u k S R V) (X : Device) :
    form u k S X (act u k R) = 0 :=
  sum_eq_zero fun e m => by rw [p.2 e m,mul_zero]

theorem square (d : u.Nodup) (p : decomposition u k S R V) :
    value R u S 0 = ∑ e ∈ boxAt u (k+1), value R u S e * value R u S e := by
  have n : form u k S R pin = value R u S 0 := by
    rw [form,sum_eq_single_of_mem 0 (origin d _),pin_score (by simp)]
    · simp
    intro e m h
    rw [pin_score ((mem_boxAt d).mp m).1]
    simp [h]
  have z : form u k S R (act u k V) = 0 := by
    rw [commute d,form_flip,annihilates p]
  rw [←n,←add_zero (∑ e ∈ boxAt u (k+1), value R u S e * value R u S e),←z,
    form,form,←sum_add_distrib]
  exact sum_congr rfl fun e m => by rw [p.1 e m,mul_add]

theorem no_mass (d : u.Nodup) (p : decomposition u k S R V)
    (q : value R u S 0 * a = 0) (m : e ∈ boxAt u (k+1)) : a * value R u S e = 0 := by
  rcases mul_eq_zero.mp q with t|t
  · rw [square d p] at t
    have z := (sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ boxAt u (k+1)) => mul_self_nonneg (value R u S i))).mp t e m
    rw [mul_self_eq_zero.mp z,mul_zero]
  rw [t,zero_mul]

end
end Erdos1189.Synthesis
