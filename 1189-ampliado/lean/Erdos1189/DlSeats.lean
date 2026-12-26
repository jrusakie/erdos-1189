import Erdos1189.DenseStock
import Erdos1189.DenseGrid

/-! Prime addresses indexed by exactly the ranges used by the controls. -/
namespace Erdos1189.Dense
open Finset
open scoped Classical
noncomputable section

structure BSupply (n D : ℕ) (B : ℕ → ℕ → ℕ) : Prop where
  bounds : ∀ i < 600*D, ∀ j < 600*D, Nat.Prime (B i j) ∧ n^2 < B i j ∧ B i j ≤ n^3
  inj : ∀ i < 600*D, ∀ j < 600*D, ∀ k < 600*D, ∀ r < 600*D,
    B i j = B k r → i = k ∧ j = r

structure GASupply (n D : ℕ) (V : Pattern) (G : BandSet → ℕ)
    (A : BandSet → ℕ → ℕ → ℕ) : Prop where
  gbounds : ∀ v ∈ V, Nat.Prime (G v) ∧ n^(200*D) < G v ∧ G v ≤ n^(200*D+1)
  ginj : ∀ v ∈ V, ∀ w ∈ V, G v = G w → v = w
  abounds : ∀ v ∈ V, ∀ m < 4, ∀ i ≤ n^(200*D-100),
    Nat.Prime (A v m i) ∧ n^(200*D-10) < A v m i ∧ A v m i ≤ n^(200*D-9)
  ainj : ∀ v ∈ V, ∀ m < 4, ∀ i ≤ n^(200*D-100),
    ∀ w ∈ V, ∀ r < 4, ∀ j ≤ n^(200*D-100), A v m i = A w r j → v = w ∧ m = r ∧ i = j

theorem card_fiber_div (S : Scope) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (S.filter fun p => p/b = a).card ≤ b := by
  have sub : (S.filter fun p => p/b = a) ⊆ Ico (b*a) (b*a+b) := by
    intro p hp
    have e := (mem_filter.mp hp).2
    have m := Nat.mod_add_div p b
    rw [e] at m
    have lt := Nat.mod_lt p hb
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  apply (card_le_card sub).trans
  rw [Nat.card_Ico,Nat.add_sub_cancel_left]

end
end Erdos1189.Dense
