import Erdos1189.RegisterActions
namespace Erdos1189.Register
open Finset Matrix
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]

/-! Summing over one coordinate of every letter requires no increase
in width, only addition of transition matrices. -/

open Erdos1189.Span Erdos1189.Tape

variable (M : Machine K α) (d : ℕ → β → Finset ℕ) (g : ℕ → β → ℕ → α)

def fold : Machine K β where
  state := M.state
  first := M.first
  turn i a := ∑ t ∈ d i a, M.turn i (g i a t)
  last := M.last

def mixed (g : ℕ → β → ℕ → α) (a : ℕ → β) (z : Index) := fun i => g i (a i) (z i)

theorem fold_read (a : ℕ → β) (h : u.Nodup) :
    read (fold M d g) a u =
    ∑ z ∈ opts (fun i => d i (a i)) u, read M (mixed g a z) u := by
  let v (i) := d i (a i)
  induction u with
  | nil => rw [opts,sum_singleton]; rfl
  | cons i u ih =>
    obtain ⟨f,n⟩ := List.nodup_cons.mp h
    rw [read,ih n,opts,sum_image (join_inj n f v),sum_product]
    change (∑ t ∈ v i, M.turn i (g i (a i) t)) *ᵥ
      (∑ z ∈ opts v u, read M (mixed g a z) u) = _
    rw [Matrix.sum_mulVec]
    apply sum_congr rfl
    intro t _
    rw [Matrix.mulVec_sum]
    apply sum_congr rfl
    intro z m
    have e : z i = 0 := off ((opts_iff n).mp m).1 f
    have l : ∀ j ∈ u, mixed g a (join i (t,z)) j = mixed g a z j := by
      intro j y
      have q : i ≠ j := fun r => f (r.symm ▸ y)
      simp [mixed,joined_off q]
    rw [read,read_ext M l]
    simp [mixed,joined e]

theorem fold_score (a : ℕ → β) (h : u.Nodup) :
    score (fold M d g) u a = ∑ z ∈ opts (fun i => d i (a i)) u,
      score M u (mixed g a z) := by
  rw [score,fold_read M d g a h]
  change M.first ⬝ᵥ (∑ z ∈ opts (fun i => d i (a i)) u, read M (mixed g a z) u) = _
  rw [dotProduct_sum]
  rfl

theorem fold_width : width (fold M d g) = width M := rfl

end
end Erdos1189.Register
