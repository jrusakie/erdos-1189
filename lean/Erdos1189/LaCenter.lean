import Erdos1189.LaTrees
import Erdos1189.LaKeys

namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed
open scoped Classical

variable {k n : ℕ} {D : Mask} {c : Piece → ℕ}

def labels (k : ℕ) (D : Mask) := ((D.sort (· ≤ ·)).map (tag k)).dedup
def arm (k n : ℕ) (D : Mask) (F : Gc.Votes) (c : Piece → ℕ) :=
  mark k c (fun a => score n (fun _ => true) D a F) (D.sort (· ≤ ·))
    ∅ (fun _ => 0) (fun _ => 2 * (threshold k - 1))
def centered (k n : ℕ) (D : Mask) (F : Gc.Votes) :=
  choose (fun i => range i.1) (arm k n D F) (labels k D) (fun _ => 0)

theorem centered_votes (k n : ℕ) (D : Mask) (F : Gc.Votes) :
    (centered k n D F).1 = Gc.centered k D (fun a => Ga.score n (fun _ => true) D a F) := by
  simp only [centered,choose_votes,arm,mark_votes,score]
  rfl

theorem label_set (k : ℕ) (D : Mask) : (labels k D).toFinset = pieces k D := by
  ext i
  simp [labels,pieces]

theorem val_counts (pos : ∀ x ∈ D, 0 < x) (hc : c ∈ centerKeys k D) :
    1 ≤ (valMarks k D c).card ∧
    (valMarks k D c).card ≤ ∑ e ∈ errors k D, (batch k D c e).card := by
  refine ⟨card_pos.mpr (Fm.generate_nonempty pos hc (ds:=D.sort (· ≤ ·))
    (fun x m => mem_sort _ |>.mp m) _),?_⟩
  rw [valMarks_eq]
  exact card_biUnion_le

theorem center_one (k : ℕ) (D : Mask) (pos : ∀ x ∈ D, 0 < x) :
    1 ≤ centerVisits k D := by
  have hc : narrow (pieces k D) (fun _ => 0) ∈ centerKeys k D :=
    narrow_mem fun _ m => mem_range.mpr (pieces_pos m)
  have a := val_counts pos hc
  exact (a.1.trans a.2).trans (single_le_sum (f:=fun c =>
    ∑ e ∈ errors k D, (batch k D c e).card) (fun _ _ => Nat.zero_le _) hc)

theorem centered_cost (k n : ℕ) (D : Mask) (F : Gc.Votes) (pos : ∀ x ∈ D, 0 < x) :
    (centered k n D F).2 ≤
      (2*(D.card+1)+(n+1)*(D.card+1)^2) * centerVisits k D := by
  have nd : (labels k D).Nodup := List.nodup_dedup _
  have lt : (labels k D).length ≤ D.card := by
    rw [← List.toFinset_card_of_nodup nd,label_set]
    exact card_image_le
  have non : ∀ i ∈ labels k D, (range i.1).Nonempty := by
    intro i hi
    have m : i ∈ pieces k D := by rw [← label_set]; exact List.mem_toFinset.mpr hi
    exact ⟨0,mem_range.mpr (pieces_pos m)⟩
  have q := key_charge (arm k n D F) nd non (fun _ => 0)
  rw [leaves_cube nd,label_set] at q
  refine q.trans ?_
  rw [centerVisits,Finset.mul_sum]
  apply sum_le_sum
  intro c hc
  obtain ⟨one,cnt⟩ := val_counts pos hc
  have mc := mark_cost (H:=(n+1)*(D.card+1)^2) pos hc
    (fun a => score n (fun _ => true) D a F) (fun _ => le_rfl) (sort_nodup D (· ≤ ·))
    (fun _ m => mem_sort _ |>.mp m) ∅ (fun _ => 0) (fun _ => 2 * (threshold k - 1))
  rw [length_sort] at mc
  refine (Nat.add_le_add (show (labels k D).length + 1 ≤ (D.card+1)*(valMarks k D c).card
    from le_trans (Nat.succ_le_succ lt) (Nat.le_mul_of_pos_right _ one)) mc).trans ?_
  unfold valMarks
  rw [show 2*(D.card+1)+(n+1)*(D.card+1)^2 =
    (D.card+1)+(D.card+1+(n+1)*(D.card+1)^2) by omega,← add_mul]
  exact Nat.mul_le_mul_left _ cnt

end Erdos1189.Sieved.Meter
