import Erdos1189.SweepWindow
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Each label carries a sequence of rows. Evaluating a column in their
determinant replaces the rows by their individual first differences. -/

variable (g : ↥U → ℕ → ↥U → K)

def panel (a : ℕ → K) (u : List ℕ) (b : Index) : Matrix (↥U) (↥U) K :=
  Matrix.of fun i => if i.val ∈ u then
    g i (b i.val+1) - a i.val • g i (b i.val) else g i (b i.val)

theorem panel_row (a : ℕ → K) (u : List ℕ) (b : Index) (i : ↥U) :
    panel g a u b i = if i.val ∈ u then
    g i (b i.val+1) - a i.val • g i (b i.val) else g i (b i.val) := rfl

theorem shift (a : ℕ → K) (i : ↥U) (b : Index) (t : i.val ∉ u) :
    panel g a u (b+step i.val 1) = (panel g a u b).updateRow i (g i (b i.val+1)) := by
  apply funext
  intro j
  by_cases e : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp [panel_row,t]
  have v : i.val ≠ j.val := fun d => e (Subtype.ext d.symm)
  rw [Matrix.updateRow_ne e]
  simp [panel_row,step_off v]

theorem insert_label (a : ℕ → K) (i : ↥U) (b : Index) (u : List ℕ) :
    panel g a (i.val::u) b = (panel g a u b).updateRow i
      (g i (b i.val+1) - a i.val • g i (b i.val)) := by
  apply funext
  intro j
  by_cases e : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp [panel_row]
  rw [Matrix.updateRow_ne e]
  simp [panel_row,e]

theorem det_step (a : ℕ → K) (i : ↥U) (b : Index) (t : i.val ∉ u) :
    (panel g a (i.val::u) b).det =
    (panel g a u (b+step i.val 1)).det - a i.val * (panel g a u b).det := by
  have v : g i (b i.val) = panel g a u b i := by simp [panel_row,t]
  rw [shift g a i b t,insert_label,sub_eq_add_neg,← neg_smul,Matrix.det_updateRow_add,
    Matrix.det_updateRow_smul,v,Matrix.updateRow_eq_self,neg_mul,sub_eq_add_neg]

def volume (Z : Type) : Chain K Z →ₗ[K] K :=
  Finsupp.linearCombination K (fun t => (panel g 0 [] t.1).det)

theorem volume_cell (b : Index) :
    volume g Z (cell b []) = (panel g 0 [] b).det := by
  simp [cell,volume]

theorem difference (a : Z → ℕ → K) (z : Z) (size : U.card ≤ k)
    (n : u.Nodup) (aU : ∀ i ∈ u, i ∈ U) (v : b.support ⊆ U) :
    volume g Z (product a k z u (cell b [])) = (panel g (a z) u b).det := by
  induction u generalizing b with
  | nil => rw [product_nil,volume_cell]; simp [panel]
  | cons i u ih =>
    obtain ⟨d,f⟩ := List.nodup_cons.mp n
    have j := aU i List.mem_cons_self
    have t : ∀ i ∈ u, i ∈ U := fun i m => aU i (by simp [m])
    have w : (b+step i 1).support ⊆ U := by
      rw [plus_support,step_support (by decide : 0 < 1)]
      exact union_subset v (singleton_subset_iff.mpr j)
    rw [product_cons, factor_product, factor_apply, bump_cell, ite_eq_left ((card_le_card w).trans size),
      map_sub,map_smul,map_sub,map_smul,ih f t w,ih f t v,smul_eq_mul]
    exact (det_step g (a z) ⟨i,j⟩ b d).symm

end
end Erdos1189.Barrier
