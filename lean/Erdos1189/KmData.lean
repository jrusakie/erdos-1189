import Erdos1189.DaCaps

/-! Scale and data for a finite window, independent of the assembly of the controls. -/
namespace Erdos1189.Dense.Km
open Finset Filter
open scoped Classical
noncomputable section

def s (u : ℕ) := 1000*u
def B (u : ℕ) := 100^(s u)
def D (u : ℕ) := 9^(s u)*B u
def b (u : ℕ) := D u ^ 3
def eps (u : ℕ) : ℝ := 1/2^u
def floorN (u : ℕ) := 2^(D u ^ 1000)

structure Window (n D b : ℕ) (V : Pattern) (F : ℕ → Scope) (ε : ℝ) : Prop where
  lower : (1-Real.log 2 - ε/2) * ((n^(600*D) : ℕ):ℝ) ≤
    ((∑ v ∈ V, ∏ i ∈ v, ∑ p ∈ F i, cap n D b v p : ℕ):ℝ)
  upper : ((∑ v ∈ V, ∏ i ∈ v, ∑ p ∈ F i, cap n D b v p : ℕ):ℝ) ≤
    (1-Real.log 2 + ε) * ((n^(600*D) : ℕ):ℝ)
  pairs : ((n^(600*D) : ℕ):ℝ)/200000 ≤
    ((∑ v ∈ Dense.pairs D V, ∏ i ∈ v, ∑ p ∈ F i, cap n D b v p : ℕ):ℝ)
  tiny : ∀ v ∈ Dense.pairs D V, ((∏ i ∈ v, ∑ p ∈ F i, cap n D b v p : ℕ):ℝ) ≤
    (ε/8) * ((n^(600*D) : ℕ):ℝ)
  room : ∀ v ∈ Dense.pairs D V, ∀ i ∈ v, 3*n^(300*D-1)+1 ≤ ∑ p ∈ F i, cap n D b v p
  overhead : 7 + (V.card:ℝ)*2 ≤ ε*n

structure Supply (n D b : ℕ) (V : Pattern) (F : ℕ → Scope) (m : ℕ → ℕ) (ε : ℝ) : Prop where
  good : Good D V
  several : 3 ≤ V.card
  few : V.card ≤ 2^(600*D)
  sub : ∀ i, F i ⊆ band n i
  grid : ∀ i ∈ V.biUnion id, (F i).card = m i ^ (600*D) ∧ 0 < m i ∧ m i ≤ n
  avg : ∀ i ∈ V.biUnion id, (∑ p ∈ F i, (p:ℝ)⁻¹) ≤ 2
  window : Window n D b V F ε

end
end Erdos1189.Dense.Km
