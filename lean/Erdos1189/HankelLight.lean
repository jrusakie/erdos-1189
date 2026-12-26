import Erdos1189.HankelCheck
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}
    {c : ℕ → α → ℕ} {x : ℕ}

/-! Sparsity by total degree. Heavy columns can be supported only
on light rows. This works over any field, with arbitrary zero modes. -/

def load (d : ℕ → Finset α) (c : ℕ → α → ℕ) :
    (u : List ℕ) → Letters d u → ℕ
  | [],_ => 0
  | i::u,b =>
    let z : ↥(d i) × Letters d u := b
    c i z.1 + load d c u z.2

abbrev Light (d : ℕ → Finset α) (c : ℕ → α → ℕ) (u : List ℕ) (n : ℕ) :=
  {b : Letters d u // load d c u b ≤ n}

def smallCount (d : ℕ → Finset α) (c : ℕ → α → ℕ) (u : List ℕ) (n : ℕ) :=
  Fintype.card (Light d c u n)

def lightPart (K : Type) [Field K] (d : ℕ → Finset α) (c : ℕ → α → ℕ)
    (u : List ℕ) (n : ℕ) : (Light d c u n → K) →ₗ[K] (Letters d u → K) where
  toFun f b := if h : load d c u b ≤ n then f ⟨b,h⟩ else 0
  map_add' f g := by ext b; by_cases h : load d c u b ≤ n <;> simp [h]
  map_smul' t f := by ext b; by_cases h : load d c u b ≤ n <;> simp [h]

def sparse (M : Machine K α) (d : ℕ → Finset α) (c : ℕ → α → ℕ)
    (k : ℕ) (u : List ℕ) :=
  ∀ b : Letters d u, column M d [] u b (nil d) ≠ 0 → load d c u b ≤ k

theorem across (h : sparse M d c k (p.reverse ++ u))
    (a : Letters d p) (b : Letters d u) (q : column M d p u b a ≠ 0) :
    load d c p a + load d c u b ≤ k := by
  induction p generalizing u with
  | nil => exact (Nat.zero_add _).symm ▸ h b q
  | cons i p ih =>
    let t : ↥(d i) × Letters d p := a
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    have g := ih h t.2 (join t.1 b) (by rwa [shift])
    change load d c p t.2 + (c i t.1 + load d c u b) ≤ k at g
    change c i t.1 + load d c p t.2 + load d c u b ≤ k
    omega

end
end Erdos1189.Hankel
