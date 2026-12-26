import Erdos1189.HankelLight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}
    {c : ℕ → α → ℕ} {x : ℕ}

/-! Cut a sparse transfer along any two thresholds invalidating
simultaneously heavy words. -/

theorem half (h : sparse M d c k (p.reverse ++ u))
    {m : ℕ} (e : k ≤ m+n+1) :
    rankAt M d p u ≤ smallCount d c p m + smallCount d c u n := by
  let A := LinearMap.range (lightPart K d c p m)
  let v := fun b : Light d c u n => column M d p u b.1
  let B := Submodule.span K (Set.range v)
  have f : layer M d p u ≤ A ⊔ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    by_cases g : load d c u b ≤ n
    · exact (le_sup_right (a:=A) (b:=B) : B ≤ A ⊔ B)
        (Submodule.subset_span (Set.mem_range_self (f:=v) (⟨b,g⟩ : Light d c u n)))
    apply (le_sup_left : A ≤ A ⊔ B)
    refine ⟨fun a => column M d p u b a.1,?_⟩
    funext a
    change (if _y : load d c p a ≤ m then column M d p u b a else 0) = column M d p u b a
    split
    · rfl
    rename_i z
    by_contra q
    have := across h a b (Ne.symm q)
    omega
  apply (Submodule.finrank_mono f).trans
  apply (Submodule.finrank_add_le_finrank_add_finrank A B).trans
  refine Nat.add_le_add ?_ ?_
  · exact (LinearMap.finrank_range_le _).trans (Module.finrank_pi K).le
  refine (finrank_span_le_card (Set.range v)).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

end
end Erdos1189.Hankel
