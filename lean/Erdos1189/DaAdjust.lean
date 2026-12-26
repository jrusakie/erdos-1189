import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Exact adjustment at large density. The last two products have
consecutive second factors. No extra rectangle is needed. -/
namespace Erdos1189.Dense
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {I : Finset ι} {A B L : ι → ℕ} {n G U : ℕ}

theorem nearly_fill (hL : ∀ i ∈ I, L i ≤ A i)
    (step : ∀ i ∈ I, B i < G) (pos : 0 < G)
    (lo : ∑ i ∈ I, L i * B i ≤ n)
    (hi : n ≤ ∑ i ∈ I, A i * B i) :
    ∃ x : ι → ℕ, (∀ i ∈ I, L i ≤ x i ∧ x i ≤ A i) ∧
      (∑ i ∈ I, x i * B i) ≤ n ∧ n < (∑ i ∈ I, x i * B i) + G := by
  induction I using Finset.induction_on generalizing n with
  | empty => exact ⟨L, by simp, by simp, by simpa using hi.trans_lt (by simpa)⟩
  | @insert i I hi' ih =>
    rw [sum_insert hi'] at lo hi
    have le := hL i (mem_insert_self ..)
    have st := step i (mem_insert_self ..)
    have l := fun j (hj : j ∈ I) => hL j (mem_insert_of_mem hj)
    have b := fun j (hj : j ∈ I) => step j (mem_insert_of_mem hj)
    let T := ∑ j ∈ I, A j * B j
    by_cases h : n ≤ L i * B i + T
    · obtain ⟨x,hx,h₁,h₂⟩ := ih l b (n := n - L i * B i) (by omega) (by unfold T at h; omega)
      refine ⟨fun j => if j = i then L i else x j, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|e
        · simpa using le
        · simp only [ite_eq_right (ne_of_mem_of_not_mem e hi')]
          exact hx _ e
      · simp only [sum_insert hi', ↓reduceIte]
        rw [sum_congr (s₂ := I) rfl
            (g := fun j => x j * B j) (fun j hj => by simp only [ite_eq_right (ne_of_mem_of_not_mem hj hi')])]
        omega
    · have hp : 0 < B i := by
        by_contra! h0
        have h0 := Nat.eq_zero_of_le_zero h0
        unfold T at h
        simp [h0] at hi h
        omega
      let q := (n - T) / B i
      have lq : L i ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have qu : q ≤ A i := Nat.div_le_of_le_mul (by rw [mul_comm]; unfold T; omega)
      have hq : q * B i ≤ n - T := Nat.div_mul_le_self ..
      have qr : n - T < q * B i + B i := by
        have t := Nat.mod_add_div (n - T) (B i)
        rw [mul_comm (B i)] at t
        have := Nat.mod_lt (n - T) hp
        unfold q
        omega
      clear_value q
      refine ⟨fun j => if j = i then q else A j, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|e
        · simpa using And.intro lq qu
        · simp only [ite_eq_right (ne_of_mem_of_not_mem e hi')]
          exact ⟨l _ e,le_rfl⟩
      · simp only [sum_insert hi', ↓reduceIte]
        rw [sum_congr (s₂ := I) rfl
            (g := fun j => A j * B j) (fun j hj => by simp only [ite_eq_right (ne_of_mem_of_not_mem hj hi')])]
        change q * B i + T ≤ n ∧ n < q * B i + T + G
        omega

theorem two_products (pos : 0 < U) (le : n < U^2) :
    ∃ x y : ℕ, U ≤ x ∧ x ≤ 3*U ∧ U ≤ y ∧ y ≤ 3*U ∧
      x*U + y*(U+1) = 2*U*U + 2*U*(U+1) + n := by
  let t := n / U
  let r := n % U
  have ht : t < U := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [sq] using le)
  have hr : r < U := Nat.mod_lt n pos
  have e : r + U*t = n := Nat.mod_add_div n U
  clear_value t r
  refine ⟨2*U+t-r,2*U+r,by omega,by omega,by omega,by omega,?_⟩
  rw [← e]
  have h : 2*U+t-r+r = 2*U+t := by omega
  calc
    _ = (2*U+t-r+r)*U + 2*U*(U+1) + r := by ring
    _ = _ := by rw [h]; ring

end
end Erdos1189.Dense
