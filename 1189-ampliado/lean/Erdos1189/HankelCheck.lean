import Erdos1189.HankelWord
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Certifying a proposed compression involves one zero test on the
difference. Its local matrix identities are sufficient, and satisfiable
at any width allowed by the cut ranks. -/

def verify (M N : Machine K α) (d : ℕ → Finset α) (u : List ℕ) :=
  ∃ C, Register.checks (plus M (minus N)) d C u

theorem equal (h : verify M N d u) (y : accepts d u a) : score M u a = score N u a := by
  obtain ⟨_,e⟩ := h
  have t := sound e a y
  rwa [plus_score,minus_score,←sub_eq_add_neg,sub_eq_zero] at t

theorem verified [Nonempty α] (n : u.Nodup) : verify M N d u ↔ together M N d u := by
  constructor
  · intro h b
    obtain ⟨a,y,rfl⟩ := obtained n b
    have e := equal h y
    rw [score,score,←spelled M y,←spelled N y] at e
    exact e
  intro h
  refine complete (plus M (minus N)) d n ?_
  intro a t
  rw [plus_score,minus_score,same h t,add_neg_cancel]

theorem certificate [Nonempty α] (M : Machine K α) (d : ℕ → Finset α)
    (n : u.Nodup) (r : ℕ) :
    (∃ N, width N ≤ r ∧ verify M N d u) ↔ fits M d r u := by
  simp only [verified n]
  exact optimal M d n r

theorem reduced [Nonempty α] (M : Machine K α) (d : ℕ → Finset α) (n : u.Nodup) :
    ∃ N, width N ≤ Nat.sqrt (volume d u) ∧ verify M N d u :=
  (certificate M d n _).mpr (floor M d u)

end
end Erdos1189.Hankel
