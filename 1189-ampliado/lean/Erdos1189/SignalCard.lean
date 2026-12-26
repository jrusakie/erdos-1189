import Erdos1189.SignalErasures
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! With the permission value known, eliminating all spoiled supports
is again a linear equation. Its output, too, is uniquely determined. -/

def cut (u : List ℕ) (M H : Readout) :=
  plus M (minus (times (change u M) H))

def safe (u : List ℕ) (k : ℕ) (M H : Readout) :=
  scan u k (times (change u M) (cut u M H))

def verified (u : List ℕ) (k r : ℕ) (Z : Bundle) (H : Readout) :=
  tests u k r Z ∧ safe u k (answer k Z) H

def reveal (u : List ℕ) (k : ℕ) (Z : Bundle) (H : Readout) :=
  cut u (answer k Z) H

variable {Z : Bundle} {H : Readout}

theorem cut_score (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (p : tests u k r Z) (H : Readout) :
    score (reveal u k Z H) u (bits S) = bit S - drops S * score H u (bits S) := by
  rw [reveal,cut,plus_score,minus_score,times_score,drop_score d v s t p,
    measured d v s t p,sub_eq_add_neg]

theorem safe_iff (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : tests u k r Z) (H : Readout) :
    safe u k (answer k Z) H ↔ ∀ S ⊆ u.toFinset, S.card ≤ k →
    drops S * score (reveal u k Z H) u (bits S) = 0 := by
  rw [safe,scan_iff d]
  refine forall_congr' fun S => forall_congr' fun s => forall_congr' fun t => ?_
  rw [times_score,drop_score d v s t p,reveal]

theorem exact (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (p : verified u k r Z H) :
    score (reveal u k Z H) u (bits S) = if IsIrreducibleCoveringSet S then 1 else 0 := by
  by_cases a : drops S = 0
  · rw [cut_score d v s t p.1,a,zero_mul,sub_zero]
    simp [bit,irreducible_iff_deletions,←drop_zero,a]
  have z := (mul_eq_zero.mp ((safe_iff d v p.1 H).mp p.2 S s t)).resolve_left a
  rw [z]
  simp [irreducible_iff_deletions,←drop_zero,a]

theorem finish (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i) (p : tests u k r Z) :
    ∃ H, verified u k r Z H := by
  refine ⟨binary u (fun S => bit S / drops S),p,(safe_iff d v p _).mpr ?_⟩
  intro S s t
  rw [cut_score d v s t p,binary_value s]
  by_cases a : drops S = 0
  · rw [a,zero_mul]
  rw [mul_div_cancel₀ _ a,sub_self,mul_zero]

theorem exists_verified (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i) (h : k ≤ r) :
    ∃ Z H, verified u k r Z H := by
  obtain ⟨Z,t⟩ := exist_tests d v h
  exact ⟨Z,finish d v t⟩

end
end Erdos1189.Indicator
