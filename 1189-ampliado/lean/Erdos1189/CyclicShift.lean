import Erdos1189.PrimeElimination
import Mathlib.Algebra.MonoidAlgebra.Basic
/-! Detect a loss of information at a prime dividing the period. -/
namespace Erdos1189.Camino
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r z p q : ℕ} {a f : ℕ → ℕ} {U X Y : Finset ℕ}
    {u : List ℕ} {b c : Index} {ξ : K} {C : Col}

abbrev Shift (K : Type) [Field K] (m : ℕ) := AddMonoidAlgebra K (ZMod m)

def stepOne (K : Type) [Field K] (m : ℕ) : Shift K m :=
  AddMonoidAlgebra.single 1 1

theorem power (K : Type) [Field K] (m j : ℕ) :
    stepOne K m ^ j = AddMonoidAlgebra.single (j : ZMod m) 1 := by
  simp [stepOne, AddMonoidAlgebra.single_pow, nsmul_eq_mul]

theorem cycle (K : Type) [Field K] (m : ℕ) : stepOne K m ^ m = 1 := by
  rw [power, ZMod.natCast_self, AddMonoidAlgebra.one_def]

def origin (K : Type) [Field K] (m : ℕ) : Shift K m →ₗ[K] K where
  toFun x := x.coeff 0
  map_add' x y := by simp
  map_smul' t x := by simp

theorem origin_power (K : Type) [Field K] (m j : ℕ) :
    origin K m (stepOne K m ^ j) = if m ∣ j then 1 else 0 := by
  rw [power]
  change (AddMonoidAlgebra.single (j : ZMod m) (1 : K)).coeff 0 = _
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ZMod.natCast_eq_zero_iff]

theorem kills (K : Type) [Field K] [Fact p.Prime] [CharP K p] (n : ℕ) :
    (1 - stepOne K (p^n)) ^ (p^n) = 0 := by
  let _ : CharP (Shift K (p^n)) p :=
    charP_of_injective_algebraMap (algebraMap K (Shift K (p^n))).injective p
  rw [sub_pow_char_pow,one_pow,cycle,sub_self]

theorem vanishes (K : Type) [Field K] [Fact p.Prime] [CharP K p] (m : ℕ)
    (h : p^n ∣ j) :
    (1 - stepOne K m) ^ (p^n) ∣ 1 - stepOne K m ^ j := by
  let _ : CharP (Shift K m) p := charP_of_injective_algebraMap (algebraMap K (Shift K m)).injective p
  obtain ⟨d,rfl⟩ := h
  rw [sub_pow_char_pow,one_pow,pow_mul]
  exact one_sub_dvd_one_sub_pow _ _

end
end Erdos1189.Camino
