import Erdos1189.LaRows

namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α] {i : α} {ds : List α} {A : α → Mask}
    {a f : α → ℕ}

/-- A proof device only. The executable never constructs this set. -/
def leaves (A : α → Mask) : List α → (α → ℕ) → Finset (α → ℕ)
  | [],a => {a}
  | i::is,a => (A i).biUnion fun u => leaves A is (Function.update a i u)

theorem leaves_away (m : f ∈ leaves A ds a) (out : i ∉ ds) : f i = a i := by
  induction ds generalizing a with
  | nil => rw [leaves,mem_singleton] at m; rw [m]
  | cons j ds ih =>
    rw [leaves,mem_biUnion] at m
    obtain ⟨r,_,t⟩ := m
    obtain ⟨ne,g⟩ := not_or.mp (mt List.mem_cons.mpr out)
    rw [ih t g,Function.update_of_ne ne]

theorem leaves_disjoint (out : i ∉ ds) (A : α → Mask) (a : α → ℕ) :
    (↑(A i) : Set ℕ).PairwiseDisjoint (fun u => leaves A ds (Function.update a i u)) := by
  intro r _ t _ ne
  refine disjoint_left.mpr fun f m h => ne ?_
  simpa using (leaves_away m out).symm.trans (leaves_away h out)

theorem leaves_nonempty (valid : ∀ i ∈ ds, (A i).Nonempty) (a : α → ℕ) :
    (leaves A ds a).Nonempty := by
  induction ds generalizing a with
  | nil => exact singleton_nonempty _
  | cons i ds ih =>
    obtain ⟨r,m⟩ := valid i List.mem_cons_self
    obtain ⟨f,h⟩ := ih (fun j u => valid j (List.mem_cons_of_mem _ u)) (Function.update a i r)
    exact ⟨f,mem_biUnion.mpr ⟨r,m,h⟩⟩

theorem leaves_votes (A : α → Mask) (pay : (α → ℕ) → Gc.Votes)
    (ds : List α) (a : α → ℕ) : (leaves A ds a).biUnion pay = Gc.choose A pay ds a := by
  induction ds generalizing a with
  | nil => simp [leaves,Gc.choose]
  | cons i ds ih =>
    ext o
    simp only [leaves,Gc.choose,← ih,mem_biUnion]
    exact ⟨fun ⟨f,⟨r,m,h⟩,t⟩ => ⟨r,m,f,h,t⟩,fun ⟨r,m,f,h,t⟩ => ⟨f,⟨r,m,h⟩,t⟩⟩

theorem leaves_cube (nd : ds.Nodup) : leaves A ds (fun _ => 0) = cube ds.toFinset A := by
  ext f
  let pay : (α → ℕ) → Gc.Votes := fun a => if a = f then {none} else ∅
  have e := (leaves_votes A pay ds (fun _ => 0)).trans (Gc.choose_eq nd)
  have z := congrArg (fun V : Gc.Votes => none ∈ V) e
  have g : ∀ a, none ∈ pay a ↔ a = f := by
    intro a
    by_cases h : a = f <;> simp [pay,h]
  simpa [g] using z

/-- Charge the sum over the actual center keys. -/
theorem key_charge (pay : (α → ℕ) → Tally) (nd : ds.Nodup)
    (valid : ∀ i ∈ ds, (A i).Nonempty) (a : α → ℕ) :
    (choose A pay ds a).2 ≤ ∑ f ∈ leaves A ds a, (ds.length+1+(pay f).2) := by
  induction ds generalizing a with
  | nil => simp [leaves,choose]
  | cons i ds ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp nd
    have h : 1 ≤ ∑ _f ∈ leaves A (i::ds) a, (1 : ℕ) := by
      simpa using (card_pos.mpr (leaves_nonempty valid a))
    have cap := ih n (fun j m => valid j (List.mem_cons_of_mem _ m))
    rw [choose,gather_cost]
    refine (Nat.add_le_add h (sum_le_sum (fun r (_ : r ∈ A i) =>
      cap (Function.update a i r)))).trans ?_
    rw [← sum_biUnion (leaves_disjoint out A a), ← leaves, ← sum_add_distrib]
    apply sum_le_sum
    intro f _
    rw [List.length_cons]
    omega

end
end Erdos1189.Sieved.Meter
