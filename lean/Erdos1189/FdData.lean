import Erdos1189.Arithmetic

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

/-! Fixed-support decisions. The arithmetic partition of the labels depends only
on k. Each block contains at most 64*threshold k labels. -/
abbrev Piece := ℕ × ℕ
def factor (k d : ℕ) := ((Icc 1 (width k)).filter (· ∣ d)).sup id
def earlier (k d : ℕ) := (Ico 1 d).filter fun e => factor k e = factor k d
def tag (k d : ℕ) : Piece := (factor k d, (earlier k d).card / (64 * threshold k))
def pieces (k : ℕ) (D : Mask) := D.image (tag k)
def block (k : ℕ) (D : Mask) (i : Piece) := D.filter fun d => tag k d = i
def smallSide (A : Mask) (a : Grid.Choice) (p r : ℕ) :=
  A.filter fun d => a d % p < r
def center (k : ℕ) (D : Mask) (c : Piece → ℕ) (a : Grid.Choice) :=
  ∀ i ∈ pieces k D, c i < i.1 ∧
    ((block k D i).filter fun d => a d % i.1 ≠ c i).card ≤ 2*(threshold k - 1)
def fork (k : ℕ) (D : Mask) (a : Grid.Choice) :=
  ∃ i ∈ pieces k D, ∃ r ∈ range (i.1+1),
     threshold k ≤ (smallSide (block k D i) a i.1 r).card ∧
     threshold k ≤ (block k D i \ smallSide (block k D i) a i.1 r).card
def cutoff (k : ℕ) := Nat.log 2 k
def edge (k : ℕ) := k + 10 * cutoff k
def FixedTest (f : ℕ → Mask → Finset (Option ℕ)) : Prop :=
  ∀ k D, (∀ d ∈ D, 1 < d) →
    (none ∈ f k D ↔ IsCoveringSet D) ∧
    ∀ d, some d ∈ f k D ↔ d ∈ D ∧ IsCoveringSet (D.erase d)

end
end Erdos1189.Fixed
