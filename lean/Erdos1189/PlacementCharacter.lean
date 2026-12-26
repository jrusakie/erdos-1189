import Erdos1189.PlacementMove
/-! Translating marks and rotating the row coordinates are adjoint. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


theorem shifted_letter (p : 0 < L) (h : IsPrimitiveRoot ξ L) (g : i ∣ L)
    (e : i ∈ S) (w : n ≤ L) :
    glyph L ξ S (advance L n S f) i = (ξ^(L/i))^n * glyph L ξ S f i := by
  have t : ((ξ^(L/i))^(L-n))⁻¹ = (ξ^(L/i))^n := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_add,Nat.sub_add_cancel w,←pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  rw [glyph,glyph,ite_eq_left e,ite_eq_left e,advance,ite_eq_left e,
      letter_mod h p g,letter,letter,pow_add,mul_inv,t]
  ring

theorem aggregate (ξ : K) (n : ℕ) (g : b.support ⊆ S) :
    (∏ i ∈ S, ((ξ^(L/i))^n)^(b i)) = (ξ^load L b)^n := by
  rw [load,Finsupp.sum_of_support_subset b g _ (by simp),←prod_pow_eq_pow_sum,←prod_pow]
  apply prod_congr rfl
  intro i _
  rw [←pow_mul,←pow_mul,←pow_mul]
  congr 1
  ring

theorem shifted_weight (p : 0 < L) (h : IsPrimitiveRoot ξ L) (v : ∀ i ∈ S, i ∣ L)
    (w : n ≤ L) :
    weight S (glyph L ξ S (advance L n S f)) b =
      (ξ^load L b)^n * weight S (glyph L ξ S f) b := by
  rw [weight,weight]
  by_cases u : b.support ⊆ S
  · rw [ite_eq_left u,ite_eq_left u,←aggregate ξ n u,←prod_mul_distrib]
    apply prod_congr rfl
    intro i m
    rw [shifted_letter p h (v i m) m w,mul_pow]
  rw [ite_eq_right u,ite_eq_right u,mul_zero]

theorem adjoint (p : 0 < L) (h : IsPrimitiveRoot ξ L) (v : ∀ i ∈ S, i ∣ L)
    (w : n ≤ L) (x : Chain K Z) :
    Span.test S (glyph L ξ S (advance L n S f)) x =
      Span.test S (glyph L ξ S f) (rotate L ξ n x) := by
  induction x using build with
  | h0 => simp
  | add s t v w => simp only [map_add,v,w]
  | mul t b l =>
    rw [map_smul,map_smul,map_smul,rotate_cell,map_smul,test_cell,test_cell,
      shifted_weight p h v w,smul_eq_mul,smul_eq_mul,smul_eq_mul]

theorem rotated_project (h : IsPrimitiveRoot ξ L) (x : Chain K Z) :
    rotate L ξ n (project L x) = project L x := by
  induction x using build with
  | h0 => simp
  | add s t v w => simp only [map_add,v,w]
  | mul t b l =>
    rw [map_smul,map_smul,project_cell]
    split
    next v => rw [rotate_cell,(h.pow_eq_one_iff_dvd _).mpr v,one_pow,one_smul]
    · rw [map_zero]

end
end Erdos1189.Fibre
