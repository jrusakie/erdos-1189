import Erdos1189.HankelBudget
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}
    {c : ℕ → α → ℕ} {x : ℕ}

/-! Width certificate for a sparse transfer. -/

def bound (u : List ℕ) (k x : ℕ) :=
  min (2^(u.length+1)*x^(k/2)) (2*(1+u.length*x)^(k/2))

theorem fits_bound (h : sparse M d c k u) (f : cheap d c u x) (y : 1 ≤ x) :
    fits M d (bound u k x) u := by
  rintro p v rfl
  have g : cheap d c p x := fun i m =>
    f i (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr m)))
  have l : cheap d c v x := fun i m => f i (List.mem_append.mpr (Or.inr m))
  have a : k ≤ k/2 + k/2 + 1 := by omega
  apply (half h a).trans
  rw [bound,List.length_append,List.length_reverse]
  refine le_min ?_ ?_
  · apply (Nat.add_le_add (count g y (k/2)) (count l y (k/2))).trans
    rw [←add_mul,pow_succ,Nat.mul_two]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  apply (Nat.add_le_add (few g (k/2)) (few l (k/2))).trans
  rw [two_mul]
  apply Nat.add_le_add <;> apply Nat.pow_le_pow_left <;>
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem affordable [Nonempty α] (n : u.Nodup) (h : sparse M d c k u)
    (f : cheap d c u x) (y : 1 ≤ x) :
    ∃ N, width N ≤ bound u k x ∧ verify M N d u :=
  (certificate M d n _).mpr (fits_bound h f y)

end
end Erdos1189.Hankel
