import Erdos1189.GcCube

namespace Erdos1189.Fixed.Gc
open Finset Grid
open scoped Classical

/-! The guard is checked before performing the continuation. -/

variable {S : Mask} {a : Grid.Choice}

def clear (S : Mask) (a : Grid.Choice) : Bool :=
  decide (∀ d ∈ S, 3 ≤ d → 2*d ∈ S → a (2*d) % d ≠ a d)

theorem clear_eq : clear S a = true ↔ separated S a := by
  rw [clear,decide_eq_true_iff]
  rfl

def mark (k : ℕ) (c : Piece → ℕ) (pay : Grid.Choice → Votes) :
    List ℕ → Mask → Grid.Choice → (Piece → ℕ) → Votes
  | [],S,a,_ => if clear S a then pay a else ∅
  | d::ds,S,a,b =>
    if clear S a then
      (Fm.available k c b d).biUnion fun r =>
        mark k c pay ds (insert d S) (Function.update a d r) (Fm.rest k c b d r)
    else ∅


theorem mark_eq (k : ℕ) (c : Piece → ℕ) (pay : Grid.Choice → Votes)
    (ds : List ℕ) (S : Mask) (a : Grid.Choice) (b : Piece → ℕ) :
    mark k c pay ds S a b = (guarded k c ds S a b).biUnion pay := by
  induction ds generalizing S a b with
  | nil =>
    by_cases h : separated S a <;> simp [mark,guarded,clear_eq,h]
  | cons d ds ih =>
    rw [mark,guarded]
    simp only [clear_eq]
    split
    · ext o
      simp only [ih,mem_biUnion]
      constructor
      · rintro ⟨r,u,f,t,p⟩
        exact ⟨f,⟨r,u,t⟩,p⟩
      · rintro ⟨f,⟨r,u,t⟩,p⟩
        exact ⟨r,u,f,t,p⟩
    · simp

def centered (k : ℕ) (D : Mask) (pay : Grid.Choice → Votes) :=
  keys k D (fun c => mark k c pay (D.sort (· ≤ ·)) ∅ (fun _ => 0)
    (fun _ => 2 * (threshold k - 1)))

theorem centered_eq (k : ℕ) (D : Mask) (pay : Grid.Choice → Votes) :
    centered k D pay = (centerKeys k D).biUnion
      fun c => (safeMarks k D c).biUnion pay := by
  simp only [centered,keys_eq,mark_eq,safeMarks]

end Erdos1189.Fixed.Gc
