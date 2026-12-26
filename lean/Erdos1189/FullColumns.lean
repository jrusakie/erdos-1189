import Erdos1189.WeighedSet
import Erdos1189.CubeAll
import Mathlib.LinearAlgebra.Dual.Lemmas
/-! In a losing pool the columns span every legal monomial in the degree box. -/
namespace Erdos1189.Row
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : K}

theorem all_cells [Fintype Z] {a : Z → ℕ → K}
    (p : ∀ z i, a z i ≠ 0) (f : u.Nodup) (n : ¬ Hittable a k u.toFinset)
    (t : k ≤ m) (h : Valid u.toFinset k e) (l : ∀ i ∈ u, e i ≤ m+1) :
    cell e [] ∈ Submodule.span K (columns a k u m) := by
  obtain ⟨y,r,w,g⟩ := exact_degree p f n _ m (cell e []) Subset.rfl t
    (Legal.term h) delta_empty (fun i a => .atom (l i (List.mem_toFinset.mp a)) _)
  have s := span_boundary (a:=a) r (fun i h => g i (List.mem_toFinset.mpr h))
  rwa [w,ground_cell,ite_eq_left rfl] at s

abbrev Form (K : Type) [Field K] (L : ℕ) := Chain K ↥(range L) →ₗ[K] K

def On (U : Finset ℕ) (k r L : ℕ) (e : Index) :=
  Valid U k e ∧ (∀ i ∈ U, e i ≤ r+1) ∧ L ∣ load L e

def ExactRows (L k r : ℕ) (u : List ℕ) (l : Form K L) :=
  ∀ b ∈ box k r u, b.support = u.toFinset →
    l (parse K _ (balance L (vertices k b u))) = 0

def stepAll (S : Finset ℕ) := Pattern.trace (fun _ => 1) S

theorem stepAll_set (S : Finset ℕ) : (stepAll S).support = S :=
  Pattern.trace_support (fun _ _ => Nat.zero_lt_one)

theorem stepAll_at (S : Finset ℕ) (i : ℕ) : stepAll S i = if i ∈ S then 1 else 0 :=
  Pattern.weight_at _ _ _

theorem up (h : b ∈ box k m u) (f : u.Nodup) (t : u.toFinset.card ≤ k) :
    b+stepAll u.toFinset ∈ box k (m+1) u ∧ (b+stepAll u.toFinset).support = u.toFinset := by
  obtain ⟨v,q⟩ := (mem_box f).mp h
  have g : (b+stepAll u.toFinset).support = u.toFinset := by
    rw [plus_support,stepAll_set,union_eq_right.mpr v.1]
  refine ⟨(mem_box f).mpr ⟨by rw [Valid,g]; exact ⟨Subset.rfl,t⟩,fun i y => ?_⟩,g⟩
  rw [Finsupp.add_apply,stepAll_at,ite_eq_left (List.mem_toFinset.mpr y)]
  exact Nat.add_le_add_right (q i y) _

theorem down (t : e.support = S) (p : e.support.card ≤ k) (v : ∀ i ∈ S, e i ≤ m+2) :
    ∃ b, Valid S k b ∧ (∀ i ∈ S, b i ≤ m+1) ∧ b+stepAll S = e := by
  have y : stepAll S ≤ e := by
    intro i
    rw [stepAll_at]
    split
    next w => exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (t.symm ▸ w))
    · exact Nat.zero_le _
  refine ⟨e - stepAll S,?_,?_,tsub_add_cancel_of_le y⟩
  · have l := Finsupp.support_mono (tsub_le_self (a:=e) (b:=stepAll S))
    exact ⟨l.trans t.subset,(card_le_card l).trans p⟩
  intro i h
  simp only [Finsupp.tsub_apply,stepAll_at,ite_eq_left h]
  have z := v i h
  omega
end
end Erdos1189.Row
