import Erdos1189.HankelBuild
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Equality of the computed function determines each cut rank.
Every width above the ranks, including zero when appropriate, is feasible. -/

theorem faces (h : together M N d (p.reverse ++ u)) :
    ∀ b : Letters d u, column M d p u b = column N d p u b := by
  induction p generalizing u with
  | nil => intro b; exact funext (fun _ => h b)
  | cons i p ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    intro b
    funext c
    let a : ↥(d i) × Letters d p := c
    exact (shift M a.1 a.2 b).symm.trans
      ((congrFun (ih h (join a.1 b)) a.2).trans (shift N a.1 a.2 b))

theorem fixed_rank (h : together M N d (p.reverse ++ u)) :
    rankAt M d p u = rankAt N d p u := by
  unfold rankAt layer
  rw [funext (faces h)]

theorem required (h : together M N d u) (b : width N ≤ r) : fits M d r u := by
  rintro p v rfl
  rw [fixed_rank h]
  exact (bounded ..).trans b

theorem optimal (M : Machine K α) (d : ℕ → Finset α) (n : u.Nodup) (r : ℕ) :
    (∃ N, width N ≤ r ∧ together M N d u) ↔ fits M d r u := by
  constructor
  · exact fun ⟨_,b,h⟩ => required h b
  intro h
  obtain ⟨N,t,y⟩ := build n h
  exact ⟨N,t.le,y⟩

theorem floor (M : Machine K α) (d : ℕ → Finset α) (u : List ℕ) :
    fits M d (Nat.sqrt (volume d u)) u := by
  rintro p v rfl
  rw [Nat.le_sqrt,←pow_two]
  exact square ..

end
end Erdos1189.Hankel
