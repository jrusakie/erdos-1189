import Erdos1189.CycleWeight
/-! Columns over the grid are rescaled rotations of the same unit cube. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

def letter (L : ℕ) (ξ : K) (z i : ℕ) : K := -((ξ ^ (L/i)) ^ z)⁻¹

theorem letter_ne (h : ξ ≠ 0) : letter L ξ z i ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ h)))

theorem letter_mod (h : IsPrimitiveRoot ξ L) (p : 0 < L) (v : i ∣ L) :
    letter L ξ (z%i) i = letter L ξ z i := by
  have t := h.pow p (Nat.div_mul_cancel v).symm
  have e : (ξ ^ (L/i)) ^ (z%i) = (ξ ^ (L/i)) ^ z := by
    exact (congrArg (fun r => (ξ ^ (L/i)) ^ (z%r)) t.eq_orderOf).trans (pow_mod_orderOf ..)
  rw [letter,letter,e]

theorem letter_inj (h : IsPrimitiveRoot ξ L) (p : 0 < L) (v : i ∣ L)
    (a : z < i) (f : j < i) (e : letter L ξ z i = letter L ξ j i) : z = j :=
  (h.pow p (Nat.div_mul_cancel v).symm).pow_inj a f (inv_inj.mp (neg_inj.mp e))

theorem rotate_bump (x : Chain K Z) :
    rotate L ξ z (bump k (step i 1) x) =
      ((ξ ^ (L/i)) ^ z) • bump k (step i 1) (rotate L ξ z x) := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g,smul_add]
  | mul t b l =>
    rw [map_smul,map_smul,map_smul,map_smul,rotate_cell,map_smul,bump_cell]
    split
    · rw [rotate_cell,load_add,load_step,pow_add,mul_pow]
      simp only [smul_smul]
      congr 1
      ring
    · simp

theorem rotate_factor (h : ξ ≠ 0) (x : Chain K Z) :
    rotate L ξ z (factor k i (-1) x) =
      ((ξ ^ (L/i)) ^ z) • factor k i (letter L ξ z i) (rotate L ξ z x) := by
  rw [factor_apply,factor_apply,map_sub,map_smul,rotate_bump,smul_sub,smul_smul,
    letter,mul_neg,mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ h))]

def marks (L : ℕ) (ξ : K) (z : ↥(range L)) (i : ℕ) := letter L ξ z.val i


def vertices (k : ℕ) (b : Index) : List ℕ → Col
  | [] => [(b,1)]
  | i::u => let P := vertices k b u; shift k i P ++ P

theorem vertices_cons (K Z : Type) [Field K] :
    parse K Z (vertices k b (i::u)) =
      factor k i (-1) (parse K Z (vertices k b u)) := by
  rw [vertices,parse_append,shift_parse,factor_apply,neg_smul,one_smul,sub_neg_eq_add]

theorem rescale (h : ξ ≠ 0) (z : ↥(range L)) (b : Index) (k : ℕ) (u : List ℕ) :
    ∃ a : K, a ≠ 0 ∧ rotate L ξ z.val (parse K _ (vertices k b u)) =
      a • product (marks L ξ) k z u (cell b []) := by
  induction u with
  | nil =>
    refine ⟨_,pow_ne_zero z.val (pow_ne_zero (load L b) h),?_⟩
    simp [vertices,parse,rotate_cell]
  | cons i u ih =>
    obtain ⟨a,r,e⟩ := ih
    refine ⟨_,mul_ne_zero (pow_ne_zero z.val (pow_ne_zero (L/i) h)) r,?_⟩
    rw [vertices_cons,rotate_factor h,e,product_cons,map_smul,mul_smul]
    rfl
end Erdos1189.Phase
