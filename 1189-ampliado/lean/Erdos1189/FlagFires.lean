import Erdos1189.FlagStep
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

/-! Compare a nonzero response with a true marked subword. Every
entry from an allowed nonzero letter is obtained by a genuine mark. -/

def fires (g : Test M) (u : List ℕ) (S : Finset ℕ) :=
  ∃ a : ℕ → ℕ, g (Register.read M (Rotation.encode S a) u) ≠ 0

def possible (g : Test M) (u : List ℕ) (S : Finset ℕ) :=
  ∃ B ⊆ S, fires g u B

def lost (g : Test M) (u : List ℕ) (S : Finset ℕ) :=
  ∃ B ⊂ S, fires g u B

theorem absent (g : Test M) (b : i ∉ S) :
    fires g (i::u) S ↔ fires (prior g i 0) u S := by
  have z (a : ℕ → ℕ) : Rotation.encode S a i = 0 := ite_eq_right b
  simp only [fires,Register.read,z]
  rfl

theorem present (g : Test M) (e : i ∉ u) (j : ℕ) (y : j < i)
    (r : fires (prior g i (j+1)) u S) : fires g (i::u) (insert i S) := by
  obtain ⟨a,h⟩ := r
  let z := Function.update a i j
  have t (m) (q : m ∈ u) : Rotation.encode (insert i S) z m = Rotation.encode S a m := by
    have d : m ≠ i := fun s => e (s ▸ q)
    simp [Rotation.encode,z,d]
  have k : Rotation.encode (insert i S) z i = j+1 := by simp [z,Rotation.encode,Nat.mod_eq_of_lt y]
  refine ⟨z,?_⟩
  rw [Register.read,k,read_ext M t]
  exact h

theorem restore (g : Test M) (e : i ∉ u) (l : 0 < i) (r : fires g (i::u) S) :
    ∃ j ∈ alphabet i, fires (prior g i j) u (S.erase i) := by
  obtain ⟨a,h⟩ := r
  have t (m) (q : m ∈ u) : Rotation.encode S a m = Rotation.encode (S.erase i) a m := by
    have d : m ≠ i := fun s => e (s ▸ q)
    simp [Rotation.encode,d]
  have k : Rotation.encode S a i ∈ alphabet i := by
    have := Nat.mod_lt (a i) l
    rw [alphabet,mem_range,Rotation.encode]
    split <;> omega
  rw [Register.read,read_ext M t] at h
  exact ⟨_,k,a,h⟩

end
end Erdos1189.Flags
