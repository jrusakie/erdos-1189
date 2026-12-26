import Erdos1189.IbData

/-! Relate the executable contraction with the incidence operations.
Preservation of all deletion flags uses the same ambient set of users. -/
namespace Erdos1189.Rapid.Ib
open Finset Incidence

variable {I J : Type} [DecidableEq I] [dj : DecidableEq J] {S : I → Finset J}
    {D : J → Finset ℕ} {U : Finset J} {A B R : Finset I} {j : J}

omit [DecidableEq I] in
theorem users_eq (S : I → Finset J) (A : Finset I) (j : J) :
    users S A j = uses S A j := by
  ext i
  simp only [users,uses,mem_filter]

omit [DecidableEq I] in
theorem merged_eq (S : I → Finset J) (R : Finset I) : merged S R = collapse S R := by
  funext z
  cases z with
  | none =>
    ext j
    simp only [merged,collapse,mem_biUnion]
  | some i => rfl

theorem contract_eq (R B : Finset I) : contract R B = pack R B := by
  ext z
  cases z with
  | none =>
    rw [mem_none]
    by_cases h : R ⊆ B <;> simp [contract,h]
  | some i =>
    rw [mem_some]
    by_cases h : R ⊆ B <;> simp [contract,h]

theorem contract_mono (R : Finset I) (b : B ⊆ A) : contract R B ⊆ contract R A := by
  rw [contract_eq,contract_eq]
  rintro (_|i)
  · exact fun h => mem_none.mpr ((mem_none.mp h).trans b)
  exact fun h => mem_some.mpr ⟨b (mem_some.mp h).1,(mem_some.mp h).2⟩

theorem contract_win (v : ∀ i, (D i).Nonempty) (m : j ∈ U) (b : B ⊆ A)
    (e : (users S A j).card = (D j).card) :
    Win D S U B ↔ Win D (merged S (users S A j)) (U.erase j) (contract (users S A j) B) := by
  rw [users_eq] at e ⊢
  rw [merged_eq,contract_eq]
  have same (a : DecidableEq J) : @Finset.erase J a U j = @Finset.erase J dj U j := by
    ext x
    simp only [mem_erase]
  have step := merge_all v m b e
  rw [same] at step
  exact step

end Erdos1189.Rapid.Ib
