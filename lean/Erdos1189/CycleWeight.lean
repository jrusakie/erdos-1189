import Erdos1189.BuildMatrix
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
/-! Filter exponents by a single divisibility test. The decision uses integers only. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

def load (L : ℕ) (b : Index) : ℕ := b.sum fun i t => t * (L/i)

theorem load_zero (L : ℕ) : load L 0 = 0 := by simp [load]

theorem load_add (L : ℕ) (b c : Index) :
    load L (b+c) = load L b + load L c :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

theorem load_step (L i : ℕ) : load L (step i 1) = L/i := by
  rw [load,step,Finsupp.sum_single_index (zero_mul _),one_mul]

noncomputable def project (L : ℕ) : Chain K Z →ₗ[K] Chain K Z :=
  extend fun b l => if L ∣ load L b then cell b l else 0

theorem project_cell (L : ℕ) (b : Index) (l : List Z) :
    project L (cell (K:=K) b l) = if L ∣ load L b then cell b l else 0 :=
  extend_cell _

theorem project_origin (L : ℕ) : project L (cell (K:=K) (Z:=Z) 0 []) = cell 0 [] := by
  rw [project_cell,load_zero,ite_eq_left (dvd_zero _)]

noncomputable def rotate (L : ℕ) (ξ : K) (z : ℕ) : Chain K Z →ₗ[K] Chain K Z :=
  extend fun b l => ((ξ ^ load L b) ^ z) • cell b l

theorem rotate_cell (L : ℕ) (ξ : K) (z : ℕ) (b : Index) (l : List Z) :
    rotate L ξ z (cell b l) = ((ξ ^ load L b) ^ z) • cell b l :=
  extend_cell _

theorem projected (h : IsPrimitiveRoot ξ L) (x : Chain K Z) :
    project L (rotate L ξ z x) = project L x := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g]
  | mul t b l =>
    rw [map_smul,map_smul,map_smul,rotate_cell,map_smul,project_cell]
    split
    next v => rw [(h.pow_eq_one_iff_dvd _).mpr v,one_pow,one_smul]
    · rw [smul_zero]

theorem character_sum (h : IsPrimitiveRoot ξ L) (n : ℕ) :
    (∑ z ∈ range L, (ξ ^ n) ^ z) = if L ∣ n then (L : K) else 0 := by
  by_cases v : L ∣ n
  · simp [(h.pow_eq_one_iff_dvd _).mpr v,v]
  rw [ite_eq_right v]
  have e : (ξ ^ n) ^ L = 1 := by rw [←pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr e))).resolve_right
    (sub_ne_zero.mpr (mt (h.pow_eq_one_iff_dvd _).mp v))

theorem sum_rotate (h : IsPrimitiveRoot ξ L) (x : Chain K Z) :
    (∑ z ∈ range L, rotate L ξ z x) = (L : K) • project L x := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,sum_add_distrib,f,g,smul_add]
  | mul t b l =>
    simp only [map_smul,rotate_cell,← smul_sum,← sum_smul,character_sum h,project_cell]
    split <;> simp [smul_comm (L:K) t]

theorem invertible_length (h : IsPrimitiveRoot ξ L) (p : 0 < L) : (L : K) ≠ 0 := by
  let _ : NeZero L := ⟨p.ne'⟩
  exact h.neZero'.out

theorem average (h : IsPrimitiveRoot ξ L) (p : 0 < L) (x : Chain K Z) :
    project L x = (L : K)⁻¹ • ∑ z ∈ range L, rotate L ξ z x := by
  rw [sum_rotate h,inv_smul_smul₀ (invertible_length h p)]
end Erdos1189.Phase
