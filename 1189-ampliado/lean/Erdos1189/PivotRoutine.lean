import Erdos1189.PivotMatch
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Concrete replacement for the existence assertion 'provider'.
The definition calls no rank, subspace membership or search on
complete words. -/

def reduce (d : ℕ → Finset α) (u : List ℕ) (z : ℕ → α) (k : ℕ) (M : Machine K α) :=
  compact d u (mask M u z k)

theorem implements {z : ℕ → α} {x : ℕ} (K : Type) [Field K] (n : u.Nodup) (k : ℕ)
    (t : ∀ i ∈ u, z i ∈ d i) (f : ∀ i ∈ u, (d i).card ≤ x) (y : 1 ≤ x) :
    contract (K:=K) d u z k x (reduce d u z k) := by
  let : Nonempty α := ⟨z 0⟩
  have b : cheap d (weight z) u x := by
    intro i h
    refine ⟨f i h,⟨z i,t i h⟩,fun s g => ?_⟩
    have e : s.val ≠ z i := fun e => g (Subtype.ext e)
    simp [weight,e]
  intro M
  refine ⟨?_,(verified n).mpr (correct n _ _)⟩
  rw [reduce,width_exact]
  apply peak_le
  intro p v e
  exact le_min (Hankel.floor _ d u p v e) (fits_bound (cut M n z k d) b y p v e)

theorem optimal_width (n : u.Nodup) (M : Machine K α) (d : ℕ → Finset α) (r : ℕ) :
    width (compact d u M) ≤ r ↔ fits M d r u :=
  ⟨required (correct n M d),fun h => by rw [width_exact]; exact peak_le h⟩

end
end Erdos1189.Pivot
