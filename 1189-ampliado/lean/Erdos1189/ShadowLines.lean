import Erdos1189.DeterminantDual
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Label the upper rows by nonzero residues. Moving n steps along a row
of slope L/i must stay in the label set. -/

variable (L : ℕ) (t : ↥U → ZMod p) (a : ℕ → ℕ)

def move (i : ↥U) (n : ℕ) := t i - (n : ZMod p) * ((L/i.val : ℕ) : ZMod p)

def distinct :=
  ∀ i j, t i ≠ 0 → t i = t j → i = j

def walks (r : ℕ) :=
  ∀ i, t i ≠ 0 → ∀ n ≤ r+1, ∃ j, t j = move L t i n ∧ t j ≠ 0

def punctured :=
  (∃ i, t i ≠ 0) ∧ ∀ z : ℕ, L ∣ z*p ∨ ∃ i, t i = 0 ∧ z ≡ a i.val [MOD i.val]

def coordinates (ξ : K) (i : ↥U) (n : ℕ) (j : ↥U) : K :=
  if t i = 0 then (if i = j then (letter L ξ (a i.val) i.val)^n else 0)
  else if t j = move L t i n ∧ t j ≠ 0 then (-1)^n else 0

theorem initial (q : distinct t) (ξ : K) : normalized (coordinates L t a ξ) := by
  intro i j
  by_cases h : t i = 0
  · simp [coordinates,h]
  by_cases f : i = j
  · subst j
    simp [coordinates,h,move]
  have v : t j ≠ t i := fun d => f (q i j h d.symm)
  simp [coordinates,h,f,move,v]

theorem low_dot (ξ : K) {i : ↥U} (m : t i = 0) (n : ℕ) (v : ↥U → K) :
    coordinates L t a ξ i n ⬝ᵥ v = (letter L ξ (a i.val) i.val)^n * v i := by
  simp [dotProduct,coordinates,m,ite_mul]

theorem high_dot (ξ : K) (q : distinct t) {i j : ↥U} (m : t i ≠ 0)
    (n : ℕ) (w : t j = move L t i n ∧ t j ≠ 0) (v : ↥U → K) :
    coordinates L t a ξ i n ⬝ᵥ v = (-1)^n * v j := by
  unfold dotProduct
  rw [sum_eq_single j]
  · simp [coordinates,m,w.1,show move L t i n ≠ 0 from w.1 ▸ w.2]
  · intro j' _ e
    have d : t j' ≠ move L t i n :=
      fun f => e (q j j' w.2 (w.1.trans f.symm)).symm
    simp [coordinates,m,d]
  simp

def witness (ξ : K) (z : ℕ) (i : ↥U) :=
  if t i = 0 then (if z ≡ a i.val [MOD i.val] then 1 else 0)
  else if L ∣ z*p then ξ ^ (z*(t i).val) else 0

theorem witness_ne (q : punctured L t a) (h : ξ ≠ 0) (z : ℕ) :
    witness L t a ξ z ≠ 0 := by
  intro e
  rcases q.2 z with l|⟨i,m,v⟩
  · obtain ⟨i,m⟩ := q.1
    have y := congrFun e i
    simp [witness,l,m,h] at y
  have y := congrFun e i
  simp [witness,m,v] at y

end
end Erdos1189.Barrier
