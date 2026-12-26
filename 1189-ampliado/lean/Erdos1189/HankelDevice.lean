import Erdos1189.HankelMask
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}
    {c : ℕ → α → ℕ} {x : ℕ}

/-! Optional compression after each displayed operation. The
contract is only about a width and local matrix equalities. -/

def limit (d : ℕ → Finset α) (u : List ℕ) (k x : ℕ) :=
  min (Nat.sqrt (volume d u)) (bound u k x)

def contract (d : ℕ → Finset α) (u : List ℕ) (z : ℕ → α) (k x : ℕ)
    (F : Machine K α → Machine K α) :=
  ∀ M, width (F M) ≤ limit d u k x ∧ verify (mask M u z k) (F M) d u

theorem provider {z : ℕ → α} (n : u.Nodup) (k : ℕ)
    (t : ∀ i ∈ u, z i ∈ d i) (f : ∀ i ∈ u, (d i).card ≤ x) (y : 1 ≤ x) :
    ∃ F : Machine K α → Machine K α, contract d u z k x F := by
  let : Nonempty α := ⟨z 0⟩
  have b : cheap d (weight z) u x := by
    intro i h
    refine ⟨f i h,⟨z i,t i h⟩,fun s g => ?_⟩
    have e : s.val ≠ z i := fun e => g (Subtype.ext e)
    simp [weight,e]
  have g (M : Machine K α) :
      ∃ N, width N ≤ limit d u k x ∧ verify (mask M u z k) N d u := by
    apply (certificate _ _ n _).mpr
    intro p v e
    exact le_min (floor _ d u p v e) (fits_bound (cut M n z k d) b y p v e)
  choose F l q using g
  exact ⟨F,fun M => ⟨l M,q M⟩⟩

theorem preserves {z : ℕ → α} {F : Machine K α → Machine K α}
    (n : u.Nodup) (g : contract d u z k x F) (M : Machine K α) (t : accepts d u a) :
    score (F M) u a = if cost z a u ≤ k then score M u a else 0 :=
  (equal (g M).2 t).symm.trans (read_mask M n z a k)

theorem limit_cost (S : Finset ℕ) {z : ℕ → α} (b : S.card ≤ k)
    (e : ∀ i ∈ u, i ∉ S → a i = z i) : cost z a u ≤ k := by
  refine (card_le_card ?_).trans b
  intro i m
  by_contra f
  obtain ⟨t,h⟩ := mem_filter.mp m
  exact h (e i (List.mem_toFinset.mp t) f)

end
end Erdos1189.Hankel
