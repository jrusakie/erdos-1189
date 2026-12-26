import Erdos1189.SignalFold
import Erdos1189.GapBracket
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Condition on an arbitrary allowed alphabet without changing the
certificate. New heights only require zeroing some letters. -/

variable {Z : Bundle} {H : Readout}

def restrictTo (D : Mask) (i t : ℕ) : ℚ := if t = 1 → i ∈ D then 1 else 0

def subtotal (u : List ℕ) (M : Readout) (j : ℕ) (D : Mask) : ℚ :=
  sumAt u j M (restrictTo D)

def limit (u : List ℕ) (M : Readout) (j x : ℕ) :=
  subtotal u M j (range (x+1))

theorem restricted (s : S ⊆ U) (D : Mask) :
    (∏ i ∈ U, restrictTo D i (bits S i)) = if S ⊆ D then 1 else 0 := by
  by_cases a : S ⊆ D
  · have h (i : ℕ) (_ : i ∈ U) : restrictTo D i (bits S i) = 1 := by
      have n : bits S i = 1 → i ∈ D := fun j => a (bit_one.mp j)
      simpa [restrictTo] using n
    simp [prod_eq_one h,a]
  obtain ⟨i,z,t⟩ := not_subset.mp a
  have n : restrictTo D i (bits S i) = 0 := by simp [restrictTo,bit_one,z,t]
  simp only [a,ite_false]
  exact prod_eq_zero (s z) n

theorem totals (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : verified u k r Z H) (t : j ≤ k) (D : Mask) :
    subtotal u (reveal u k Z H) j D =
    (((u.toFinset.powersetCard j).filter IsIrreducibleCoveringSet).filter (· ⊆ D)).card := by
  rw [subtotal,distribution d v p t,← sum_boole]
  exact sum_congr rfl fun _ m => restricted (mem_powersetCard.mp (mem_filter.mp m).1).1 _

theorem positive_iff (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : verified u k r Z H) (t : j ≤ k) (D : Mask) :
    0 < subtotal u (reveal u k Z H) j D ↔
      ∃ S ⊆ u.toFinset, IsIrreducibleCoveringSet S ∧ S.card = j ∧ S ⊆ D := by
  rw [totals d v p t,Nat.cast_pos,card_pos]
  simp only [Finset.Nonempty,mem_filter,mem_powersetCard]
  exact exists_congr fun _ => ⟨fun h => ⟨h.1.1.1,h.1.2,h.1.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.1,h.2.2.1⟩,h.2.1⟩,h.2.2.2⟩⟩

theorem counted (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (p : verified u k r Z H) (t : j ≤ k) (y : x ≤ n) (c : Profile.core k n ⊆ u.toFinset) :
    limit u (reveal u k Z H) j x = RankGap.mass j x := by
  rw [limit,totals d v p t,RankGap.measured]
  congr 2
  ext S
  rw [mem_filter,mem_filter,mem_powersetCard,RankGap.mem_boxSet]
  constructor
  · exact fun h => ⟨h.1.2,h.1.1.2,fun i m => Nat.le_of_lt_succ (mem_range.mp (h.2 m))⟩
  rintro ⟨b,e,g⟩
  exact ⟨⟨⟨(Profile.kept b (e.le.trans t) (fun i z => (g i z).trans y)).trans c,e⟩,b⟩,
    fun _ m => mem_range.mpr (Nat.lt_succ_of_le (g _ m))⟩

end
end Erdos1189.Indicator
