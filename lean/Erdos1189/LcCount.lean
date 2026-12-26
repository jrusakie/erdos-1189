import Erdos1189.LcSearch
import Erdos1189.LcScale

namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed Filter
open scoped Classical

variable {k v B : ℕ}

theorem scaled_visits :
    ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*4+1) ≤ width k → ∀ D ⊆ finalStock k, D.card ≤ Fixed.edge k →
      (test k D).2 * y^(k/16) ≤ B^k * k.factorial := by
  obtain ⟨C,c⟩ := visits_saving
  obtain ⟨m,e⟩ := eventually_atTop.1 small_period
  refine ⟨2^1100 * C,?_⟩
  filter_upwards [final_range,eventually_ge_atTop 5,eventually_ge_atTop m]
    with k s l g
  intro y u p w D t b
  rw [←pow_succ'] at w
  have a := test_scale l (wide_of_power u w).1 s t (e (4*k) (by omega))
  refine le_trans (Nat.mul_le_mul_right _ a) ?_
  rw [mul_pow,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (c k l y u p w D (t.trans s) b)

theorem outer_scaled (l : 5 ≤ k)
    (g : ∀ D ⊆ finalStock k, D.card ≤ Fixed.edge k → (test k D).2 * v ≤ B) :
    total k * v ≤ 2 * (Pruned.search k).1.2 * B := by
  have r : 1*v ≤ B := (Nat.mul_le_mul_right v (test_one k ∅)).trans
    (g _ (empty_subset _) (by simp))
  rw [one_mul] at r
  have a := Outer.search_bound test test_votes l g
  simp only [total,same,add_mul]
  rw [two_mul,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ r) a

theorem outer_count : ∀ᶠ k : ℕ in atTop, (Pruned.search k).1.2 ≤ (2^4)^k := by
  filter_upwards [final_range,Pruned.stable_saving 0 1] with k s g
  rw [one_mul] at g
  have b : (finalStock k).card ≤ 4*k := (card_le_card s).trans (by rw [Nat.card_Icc]; omega)
  have f : level (finalStock k) (k+0) ⊆ (finalStock k).powerset :=
    fun _ h => mem_powerset.mpr (mem_level.mp h).1
  refine (g.le.trans (card_le_card f)).trans ?_
  rw [card_powerset,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) b

theorem scaled_total :
    ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*4+1) ≤ width k → total k * y^(k/16) ≤ B^k * k.factorial := by
  obtain ⟨C,c⟩ := scaled_visits
  refine ⟨2 * 2^4 * C,?_⟩
  filter_upwards [eventually_ge_atTop 5,outer_count,c] with k l h r
  intro y u p w
  refine (outer_scaled l (r y u p w)).trans ?_
  rw [mul_pow,mul_pow,mul_assoc (2^k * (2^4)^k)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_self_pow (by omega) _) h)

/-- The charge includes the pruned outer counter and the cost of the
actual inner traversals, with multiplicity. -/
theorem saving :
    ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop,
      (total k * D^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b := by
  obtain ⟨B,h⟩ := scaled_total
  obtain ⟨n,g⟩ := eventually_atTop.1 h
  let value := fun k => if n ≤ k then total k else 0
  have a : ∃ B C : ℕ, ∀ k : ℕ, 5 ≤ k → ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*C+1) ≤ width k → value k * y^(k/16) ≤ B^k * k.factorial := by
    refine ⟨B,4,fun k _ y u l w => ?_⟩
    unfold value
    split
    next t => exact g k t y u l w
    · simp
  obtain ⟨b,t,r⟩ := Grid.Stream.log_saving value a
  refine ⟨b,t,fun D => ?_⟩
  filter_upwards [r D,eventually_ge_atTop n] with k z e
  simpa only [value,ite_eq_left e] using z

end Erdos1189.Sieved.Meter
