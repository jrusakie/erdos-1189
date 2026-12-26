import Erdos1189.SignalTables
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Each summand starts the entire permission test afresh at a smaller
mask. Previously chosen owners or marks are never frozen. -/

def ask (i : ℕ) : Readout := allOf ℚ (fun j a => i = j → a = 1)

def omitAt (M : Readout) (i : ℕ) : Readout :=
  reletter M (fun j a => if j = i then 0 else a)

def change (u : List ℕ) (M : Readout) :=
  total (fun i => times (ask i) (omitAt M i)) u

def drops (S : Mask) : ℚ := ∑ i ∈ S, bit (S.erase i)

theorem ask_score (b : i ∈ u.toFinset) (S : Mask) :
    score (ask i) u (bits S) = if i ∈ S then 1 else 0 := by
  rw [ask,all_score]
  simp only [bit_one]
  have z : (∀ j ∈ u, i = j → j ∈ S) ↔ i ∈ S :=
    ⟨fun h => h i (List.mem_toFinset.mp b) rfl,fun h _ _ e => e ▸ h⟩
  simp only [z]

theorem omit_score (u : List ℕ) (S : Mask) (i : ℕ) (M : Readout) :
    score (omitAt M i) u (bits S) = score M u (bits (S.erase i)) := by
  rw [omitAt,reletter_score]
  apply score_ext
  intro j _
  by_cases q : j = i <;> simp [q,bits]

theorem change_score (d : u.Nodup) (s : S ⊆ u.toFinset) (M : Readout) :
    score (change u M) u (bits S) = ∑ i ∈ S, score M u (bits (S.erase i)) := by
  rw [change,total_score _ _ _ d]
  refine Eq.trans (sum_subset s ?_).symm (sum_congr rfl ?_)
  · intro i m z
    rw [times_score,ask_score m]
    simp [z]
  intro i z
  rw [times_score,ask_score (s z),omit_score]
  simp [z]

theorem drop_score (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) {Z : Bundle} (p : tests u k r Z) :
    score (change u (answer k Z)) u (bits S) = drops S := by
  rw [change_score d s]
  exact sum_congr rfl fun i _ => measured d v ((erase_subset i S).trans s)
    ((card_le_card (erase_subset i S)).trans t) p

theorem drop_zero (S : Mask) :
    drops S = 0 ↔ ∀ i ∈ S, ¬IsCoveringSet (S.erase i) := by
  have n (i : ℕ) (_ : i ∈ S) : 0 ≤ bit (S.erase i) := by unfold bit; split <;> norm_num
  rw [drops,sum_eq_zero_iff_of_nonneg n]
  simp [bit]

end
end Erdos1189.Indicator
