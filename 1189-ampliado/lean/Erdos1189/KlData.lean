import Erdos1189.DaPortable
import Erdos1189.DaTags

/-! Arithmetic interface, independent of the upper layout. -/
namespace Erdos1189.Dense.Kl
open Finset Filter
open scoped Classical
noncomputable section

def Lower (n : ℕ) (M : Scope) : Prop :=
  ∃ low : ℕ, low ≤ n^2 ∧ ∀ H : ℕ, n^3 ≤ H → ∀ G : Goods,
    Fits n M (lowN n M) H G → ReadsLow (lowN n M) G → Critical (G.map Prod.fst) →
    ∃ A, IsIrreducibleCoveringSet A ∧ A.card = low + G.card ∧ ∀ a ∈ A, a ≤ H

structure Input (D n s : ℕ) (M R : Scope) : Prop where
  sub : R ⊆ M
  card : R.card = s
  primes : ∀ p ∈ M, Nat.Prime p ∧ p ≤ n
  large : ∀ p ∈ R, 8 * D^3 * (s + (600*D)^2 + 2) < p
  sep : ∀ q ∈ M \ R, s + ∑ p ∈ R, p < q
  tags : supplyTags 1 (fun _ => M) n (2 * D^3)
  reserve : Reserve n M (n^(600*D))
  lower : Lower n M

def Contract : Prop :=
  ∀ᶠ D : ℕ in atTop, ∀ n : ℕ, 2^(D^1000) ≤ n →
    ∀ s : ℕ, 3 ≤ s → s ≤ 2^(600*D) → ∃ M R : Scope, Input D n s M R

end
end Erdos1189.Dense.Kl
