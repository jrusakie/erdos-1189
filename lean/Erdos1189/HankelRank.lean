import Erdos1189.HankelEnds
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Each two-sided flattening has rank at most the program width
and at most each of the two word counts. -/

def layer (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :=
  Submodule.span K (Set.range (column M d p u))

def rankAt (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :=
  Module.finrank K (layer M d p u)

theorem lifted (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) (b : Letters d u) :
    column M d p u b ∈ layer M d p u := Submodule.subset_span (Set.mem_range_self _)

theorem bounded (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :
    rankAt M d p u ≤ width M := by
  have t : layer M d p u ≤ LinearMap.range (trace M d p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact ⟨right M d u b,rfl⟩
  refine (Submodule.finrank_mono t).trans ((LinearMap.finrank_range_le _).trans ?_)
  exact (Module.finrank_pi K).le

theorem rows (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :
    rankAt M d p u ≤ volume d p := by
  refine (Submodule.finrank_le (layer M d p u)).trans ?_
  rw [Module.finrank_pi,size]

theorem cols (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :
    rankAt M d p u ≤ volume d u := by
  refine (finrank_span_le_card (Set.range (column M d p u))).trans ?_
  rw [Set.toFinset_card,←size d u]
  exact Fintype.card_range_le _

theorem square (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) :
    rankAt M d p u ^ 2 ≤ volume d (p.reverse ++ u) := by
  have e : volume d (p.reverse ++ u) = volume d p * volume d u := by
    simp [volume]
  rw [e,pow_two]
  exact Nat.mul_le_mul (rows ..) (cols ..)

end
end Erdos1189.Hankel
