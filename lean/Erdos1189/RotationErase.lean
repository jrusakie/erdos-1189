import Erdos1189.RotationEliminate
import Erdos1189.SignalLetters
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}

/-! Each test takes the SAME fully quantified program on a newly
erased mask. It has no access to the marks of the proposed witness. -/

def erased (M : Machine K ℕ) (i : ℕ) :=
  reletter M (fun j (t : ℕ) => if j = i then 0 else t)

def required (M : Machine K ℕ) (i : ℕ) :=
  flip (times (allOf K (fun j (t : ℕ) => j = i → t ≠ 0)) (erased M i))

def essential (F : Machine K ℕ → Machine K ℕ) (M : Machine K ℕ) :
    List ℕ → Machine K ℕ
  | [] => M
  | i::w => F (times (essential F M w) (required M i))

theorem erase_value (M : Machine K ℕ) (i : ℕ) (a : ℕ → ℕ) :
    evalAt (erased M i) u S a = evalAt M u (S.erase i) a := by
  rw [evalAt,erased,reletter_score,evalAt]
  congr 1
  funext j
  by_cases q : j = i <;> simp [encode,q]

theorem need_value (f : faithful u k F) (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) (t : i ∈ u) :
    evalAt (required (positiveRows F u) i) u S (fun _ => 0) =
      showBit K (i ∈ S → ¬ IsCoveringSet (S.erase i)) := by
  have y : (∀ j ∈ u, j = i → encode S (fun _ => 0) j ≠ 0) ↔ i ∈ S := by
    constructor
    · intro l
      simpa [encode] using l _ t rfl
    rintro h _ _ rfl
    simp [encode,h]
  rw [required,flipping,evalAt,times_score,all_score]
  simp only [y]
  have E := erase_value (u:=u) (S:=S) (positiveRows F u) i (fun _ => 0)
  unfold evalAt at E
  have W := coverable f d v ((erase_subset i S).trans s) ((card_le_card (erase_subset i S)).trans b)
  unfold evalAt at W
  rw [E,W]
  by_cases m : i ∈ S <;> by_cases q : IsCoveringSet (S.erase i) <;> simp [showBit,m,q]

theorem rejected (f : faithful u k F) (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) (t : w.toFinset ⊆ u.toFinset) :
    evalAt (essential F (positiveRows F u) w) u S (fun _ => 0) =
      showBit K (IsCoveringSet S ∧ ∀ i ∈ w, i ∈ S → ¬ IsCoveringSet (S.erase i)) := by
  induction w with
  | nil => simp [essential,coverable f d v s b]
  | cons i w ih =>
    rw [List.toFinset_cons,insert_subset_iff] at t
    rw [essential,f _ _ _ s b,evalAt,times_score]
    change evalAt _ _ _ _ * evalAt _ _ _ _ = _
    rw [ih t.2,need_value f d v s b (List.mem_toFinset.mp t.1),and_bit]
    simp only [List.forall_mem_cons,and_left_comm,and_comm]

theorem critical (f : faithful u k F) (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) :
    evalAt (essential F (positiveRows F u) u.reverse) u S (fun _ => 0) =
      showBit K (IsIrreducibleCoveringSet S) := by
  rw [rejected f d v s b (by simp),irreducible_iff_deletions]
  congr 2
  simp only [List.mem_reverse]
  exact propext ⟨fun h i m => h i (List.mem_toFinset.mp (s m)) m,fun h i _ => h i⟩

end
end Erdos1189.Rotation
