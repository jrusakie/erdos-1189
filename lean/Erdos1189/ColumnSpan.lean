import Erdos1189.DegreeDescent
/-! Project the bounded identity to the column space at chain length zero. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def columns (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (r : ℕ) : Set (Chain K Z) :=
  {y | ∃ b : Index, Valid u.toFinset k b ∧ (∀ i ∈ u, b i ≤ r) ∧
        ∃ z, product a k z u (cell b []) = y}

def certificate (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (r : ℕ) :=
  cell 0 [] ∈ Submodule.span K (columns a k u r)

def ground : Chain K Z →ₗ[K] Chain K Z :=
  extend fun b l => if l = [] then cell b l else 0

theorem ground_cell : ground (cell (K:=K) b l) = if l = [] then cell b l else 0 :=
  extend_cell _

theorem ground_tag (x : Chain K Z) : ground (tag z x) = 0 := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g,add_zero]
  | mul t b l => simp [ground_cell]

theorem ground_bump (x : Chain K Z) : ground (bump k b x) = bump k b (ground x) := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g]
  | mul t b l =>
    cases l <;> simp only [map_smul,bump_cell,ground_cell] <;> split <;> simp [ground_cell,bump_cell, *]

theorem ground_row (x : Chain K Z) : ground (product a k z u x) = product a k z u (ground x) := by
  induction u with
  | nil => rfl
  | cons i u h =>
    rw [product_cons,product_cons,factor_apply,factor_apply,map_sub,ground_bump,map_smul,h]

theorem span_boundary (p : Legal u.toFinset k x) (q : ∀ i ∈ u, Below i r x) :
    ground (delta a k u x) ∈ Submodule.span K (columns a k u r) := by
  have g : within (fun b => Valid u.toFinset k b ∧ ∀ i ∈ u, b i ≤ r) x :=
    fun t m => ⟨p t m,fun i v => q i v t m⟩
  apply under g
  · rw [map_zero,map_zero]; exact Submodule.zero_mem _
  · intros x y s t; rw [map_add,map_add]; exact Submodule.add_mem _ s t
  · intro j b l s
    rw [map_smul,map_smul]
    apply Submodule.smul_mem
    cases l with
    | nil => rw [delta_empty,map_zero]; exact Submodule.zero_mem _
    | cons z l =>
      rw [delta_cons,map_sub,ground_tag,sub_zero,ground_row,ground_cell]
      split
      next h =>
        subst l
        exact Submodule.subset_span ⟨b,s.1,s.2,z,rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _

theorem full_span [Fintype Z] (p : ∀ z i, a z i ≠ 0) (f : u.Nodup)
    (n : ¬ Hittable a k u.toFinset) : certificate a k u k := by
  obtain ⟨y,h,v,g⟩ := bounded_identity p f n
  have s := span_boundary (a:=a) h g
  rwa [v,ground_cell,ite_eq_left rfl] at s

end
end Erdos1189.Span
