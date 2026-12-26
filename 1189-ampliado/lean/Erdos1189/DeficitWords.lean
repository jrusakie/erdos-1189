import Erdos1189.BundleEquiv
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R H : Finset I} {j : J} {s : ℕ}
    {P Q : Finset (Option I)}

/-! Missing projections. The missing words are counted on W only,
which may be strictly smaller than the exterior alphabet U. -/

variable {a : I → J → ℕ} {x y : J → ℕ}

abbrev Words (D : J → Finset ℕ) (U : Finset J) := ∀ j : ↥U, ↥(D j)

def valid (D : J → Finset ℕ) (U : Finset J) (x : J → ℕ) := ∀ j ∈ U, x j ∈ D j

def wordOf (h : valid D U x) : Words D U := fun j => ⟨x j,h _ j.2⟩

def letters (z : Words D U) (j : J) := if m : j ∈ U then (z ⟨j,m⟩).val else 0

def projectTo (W : Finset J) (x : J → ℕ) (j : J) := if j ∈ W then x j else 0

def legalMarks (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J)
    (A : Finset I) (a : I → J → ℕ) := ∀ i ∈ A, ∀ j ∈ U, j ∈ S i → a i j ∈ D j

def misses (S : I → Finset J) (U : Finset J) (A : Finset I)
    (a : I → J → ℕ) (x : J → ℕ) := ∀ i ∈ A, ¬Reads S U x (a i) i

def blanks (D : J → Finset ℕ) (S : I → Finset J) (U W : Finset J)
    (A : Finset I) (a : I → J → ℕ) :=
  ((univ : Finset (Words D U)).filter fun z => misses S U A a (letters z)).image
    (fun z => projectTo W (letters z))

theorem restrict_word (h : valid D U x) (m : j ∈ U) :
    letters (wordOf h) j = x j := by simp [letters,wordOf,m]

theorem valid_letters (z : Words D U) : valid D U (letters z) := by
  intro j m
  simpa only [letters,dite_eq_left m] using (z ⟨j,m⟩).2

theorem missed_iff (w : W ⊆ U) :
    y ∈ blanks D S U W A a ↔
      ∃ x, valid D U x ∧ misses S U A a x ∧ projectTo W x = y := by
  constructor
  · intro h
    obtain ⟨z,m,e⟩ := mem_image.mp h
    exact ⟨_,valid_letters z,(mem_filter.mp m).2,e⟩
  rintro ⟨x,h,t,rfl⟩
  refine mem_image.mpr ⟨wordOf h,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro i b p
    apply t i b
    intro j q l
    rw [←restrict_word h q]
    exact p _ q l
  funext j
  by_cases q : j ∈ W
  · simp [projectTo,q,restrict_word h (w q)]
  simp [projectTo,q]

theorem projected_read {i : I} (h : S i ∩ U = W) :
    Reads S U x y i ↔ projectTo W x = projectTo W y := by
  constructor
  · intro p
    ext j
    by_cases q : j ∈ W
    · obtain ⟨r,t⟩ := mem_inter.mp (h.symm ▸ q : j ∈ S i ∩ U)
      simp [projectTo,q,p _ t r]
    simp [projectTo,q]
  intro e j m t
  have q : j ∈ W := h ▸ mem_inter.mpr ⟨t,m⟩
  simpa [projectTo,q] using congrFun e j

end
end Erdos1189.Incidence
