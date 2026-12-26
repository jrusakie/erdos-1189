import Erdos1189.SelectiveSort
import Erdos1189.SignalLetters
namespace Erdos1189.Selective
open Finset
noncomputable section
open scoped Classical
open Erdos1189.Grid Erdos1189.Register Erdos1189.Indicator Matrix
variable {k i j n x : ℕ} {u w : List ℕ} {S T U D A : Mask}
    {M : Readout} {q : ℕ → ℚ} {l : List Mask}

/-! Optimize any additive rational cost, allowing negative costs and
arbitrary cancellations in a rational program. -/

def price (q : ℕ → ℚ) (S : Mask) := ∑ i ∈ S, q i
def column (M : Readout) (u : List ℕ) (S : Mask) := Register.read M (bits S) u
def fork (i : ℕ) (l : List Mask) := l ++ l.map (insert i)
def bank (M : Readout) (q : ℕ → ℚ) : List ℕ → List Mask
  | [] => keep (column M []) (price q) [∅]
  | i::u => keep (column M (i::u)) (price q) (fork i (bank M q u))

def attachLike (i : ℕ) (S T : Mask) := if i ∈ S then insert i T else T

theorem bank_width (M : Readout) (q : ℕ → ℚ) (u : List ℕ) :
    (bank M q u).length ≤ Register.width M := by
  cases u <;> rw [bank] <;> exact (width ..).trans (Module.finrank_pi ℚ).le

theorem inside (h : T ∈ bank M q u) : T ⊆ u.toFinset := by
  induction u generalizing T with
  | nil =>
    rw [bank] at h
    obtain rfl := List.mem_singleton.mp (kept h)
    exact empty_subset _
  | cons i u ih =>
    rw [bank] at h
    rw [List.toFinset_cons]
    rcases List.mem_append.mp (kept h) with t|t
    · exact (ih t).trans (subset_insert ..)
    obtain ⟨B,m,rfl⟩ := List.mem_map.mp t
    exact insert_subset_insert i (ih m)

theorem forked (t : T ∈ l) (i : ℕ) (S : Mask) : attachLike i S T ∈ fork i l := by
  rw [fork,List.mem_append,attachLike]
  split
  · exact Or.inr (List.mem_map.mpr ⟨T,t,rfl⟩)
  exact Or.inl t

theorem more (n : i ∉ u) (s : T ⊆ u.toFinset)
    (w : price q (S.erase i) ≤ price q T) : price q S ≤ price q (attachLike i S T) := by
  have z : i ∉ T := fun h => n (List.mem_toFinset.mp (s h))
  unfold price at *
  rw [attachLike]
  split
  next b => rw [sum_insert z,←add_sum_erase S q b]; exact add_le_add_right w _
  next b => rwa [erase_eq_of_notMem b] at w

theorem ahead (n : i ∉ u) (M : Readout) (S : Mask) :
    column M (i::u) S = (M.turn i (bits S i)).mulVecLin (column M u (S.erase i)) := by
  rw [column,Register.read,Matrix.mulVecLin_apply]
  refine congrArg ((M.turn i (bits S i)).mulVec) (read_ext M ?_)
  intro j b
  have f : j ≠ i := fun e => n (e ▸ b)
  simp [bits,f]

theorem attach_value (n : i ∉ u) (s : T ⊆ u.toFinset) (M : Readout) (S : Mask) :
    column M (i::u) (attachLike i S T) = (M.turn i (bits S i)).mulVecLin (column M u T) := by
  rw [ahead n]
  have z : i ∉ T := fun h => n (List.mem_toFinset.mp (s h))
  have a : (attachLike i S T).erase i = T := by
    unfold attachLike
    split <;> simp [z]
  have b : bits (attachLike i S T) i = bits S i := by
    by_cases t : i ∈ S <;> simp [attachLike,bits,t,z]
  rw [a,b]

end
end Erdos1189.Selective
