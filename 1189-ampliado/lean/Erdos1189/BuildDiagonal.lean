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

/-! Coordinatewise division without examining any coordinate.
Only rational scalar divisions with nonzero denominators are needed. -/

def diagonal (u : List ℕ) (Q : Readout) : Scheme Readout :=
  ⟨fixed 0,mix,times Q,scalar u⟩

def divide (u : List ℕ) (Q B : Readout) :=
  (diagonal u Q).project (2^u.length) B

theorem diagonal_model (d : u.Nodup) (Q : Readout) :
    Model (diagonal u Q) (onSets u) where
  start i := by simp [diagonal,onSets,times_score,fixed_score d]
  step x t y i := mix_score d x t y _
  image x t y i := by simp only [diagonal,onSets,times_score,mix_score d]; ring
  reads := scalar_dot d
  symmetric x y := by
    simp only [diagonal,scalar_sum d]
    apply sum_congr rfl
    intro i _
    simp only [times_score]
    ring

theorem divided (d : u.Nodup) (s : S ⊆ u.toFinset) (Q B : Readout) :
    let a := divide u Q B
    score B u (bits S) = score a.1 u (bits S) + score Q u (bits S) * score a.2 u (bits S) ∧
    score Q u (bits S) * score a.1 u (bits S) = 0 := by
  have t : Fintype.card ↥u.toFinset.powerset ≤ 2^u.length := by
    rw [Fintype.card_coe,card_powerset,List.toFinset_card_of_nodup d]
  obtain ⟨p,q⟩ := (diagonal_model d Q).split t B
  exact ⟨(p ⟨S,mem_powerset.mpr s⟩).trans
    (congrArg (_ + ·) (times_score _ _ _ _)),(times_score _ _ _ _).symm.trans
      (q ⟨S,mem_powerset.mpr s⟩)⟩

def fix (u : List ℕ) (M : Readout) := (divide u (change u M) M).2

theorem safe_fix (d : u.Nodup) (k : ℕ) (M : Readout) : safe u k M (fix u M) := by
  rw [safe,scan_iff d]
  intro S s _
  obtain ⟨p,q⟩ := divided d s (change u M) M
  rw [times_score,cut,plus_score,minus_score,times_score,fix,p,add_neg_cancel_right]
  exact q

end
end Erdos1189.Synthesis
