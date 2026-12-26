import Erdos1189.ShadowDivisors
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Label the upper part of the punctured divisor family using Hall's permutation. -/

variable (f : ZMod (p-1) → ZMod p)

def symbol (i : ↥(deficit p)) : ZMod p :=
  if w : ∃ j, i.val = label p j then f (-w.choose) else 0

theorem symbol_label [NeZero (p-1)] (q : p.Prime) (j : ZMod (p-1)) :
    symbol f ⟨label p j,high_label q j⟩ = f (-j) := by
  have t : ∃ l, label p j = label p l := ⟨j,rfl⟩
  rw [symbol,dite_eq_left t,← injective q t.choose_spec]

theorem symbol_low (q : p.Prime) (h : 3 ≤ p) {i : ↥(deficit p)}
    (y : i.val = 2^n) : symbol f i = 0 := by
  have d : ¬∃ j, i.val = label p j := by
    rintro ⟨j,e⟩
    exact coprime q h n (by rw [←y,e,label]; exact dvd_mul_left _ _)
  rw [symbol,dite_eq_right d]

theorem symbol_eq [NeZero (p-1)] (q : p.Prime) (i : ↥(deficit p))
    (h : symbol f i ≠ 0) : ∃ j, i = ⟨label p j,high_label q j⟩ := by
  by_contra v
  have d : ¬∃ j, i.val = label p j := fun ⟨j,e⟩ => v ⟨j,Subtype.ext e⟩
  exact h (by rw [symbol,dite_eq_right d])

theorem disjoint [NeZero (p-1)] (q : p.Prime) (v : Function.Injective f) :
    distinct (symbol f) := by
  intro i j m e
  have n : symbol f j ≠ 0 := e ▸ m
  obtain ⟨l,rfl⟩ := symbol_eq _ q i m
  obtain ⟨b,rfl⟩ := symbol_eq _ q j n
  rw [symbol_label f q,symbol_label f q] at e
  rw [neg_injective (v e)]

theorem move_avoids [Fact p.Prime] [NeZero (p-1)] (h : 3 ≤ p)
    (u : ∀ x ≠ 0, ∃ i, f i = x)
    (v : ∀ i (n : ℕ), n ≤ (p-1)/2 → f i ≠ n * dyadic p i)
    (b : r < (p-1)/2) : walks (period (deficit p)) (symbol f) r := by
  have q : p.Prime := Fact.out
  apply full_walks
  · intro x a
    obtain ⟨j,e⟩ := u x a
    refine ⟨⟨label p (-j),high_label q _⟩,?_⟩
    rw [symbol_label f q,neg_neg,e]
  intro i m n _ z
  obtain ⟨j,rfl⟩ := symbol_eq _ q i m
  rw [symbol_label f q,slope h]
  exact v (-j) n (by omega)

theorem puncture [NeZero (p-1)] (q : p.Prime) (h : 3 ≤ p) (e : ∀ i, f i ≠ 0) :
    punctured (period (deficit p)) (symbol f) (· / 2) := by
  refine ⟨⟨⟨label p 0, high_label q 0⟩,by rw [symbol_label f q]; exact e _⟩,?_⟩
  intro z
  by_cases y : 2^(p-1) ∣ z
  · left
    rw [full_period q h]
    exact mul_dvd_mul y (dvd_refl _)
  have g : ¬ (2:ℤ)^(p-1) ∣ (z:ℤ) := by exact_mod_cast y
  obtain ⟨b,o,v⟩ := low_bit z _ g
  right
  refine ⟨⟨2^(b+1),low_label q (by omega) o⟩,symbol_low _ q h (n:=b+1) rfl,?_⟩
  change z ≡ 2^(b+1)/2 [MOD 2^(b+1)]
  rw [show (2:ℕ)^(b+1)/2 = 2^b from by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]]
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact v

end
end Erdos1189.Barrier
