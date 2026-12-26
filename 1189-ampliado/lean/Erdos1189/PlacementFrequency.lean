import Erdos1189.PlacementShift
/-! Characters and a private residue give an entire coset of frequencies. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


def coefficient (L : ℕ) (ξ : K) (f : ℕ → K) (n : ℕ) :=
  ∑ z ∈ range L, ((ξ^n)^z)⁻¹ * f z

theorem power_same (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (e : ξ^i = ξ^j) : i ≡ j [MOD L] := by
  apply h.pow_inj (Nat.mod_lt i p) (Nat.mod_lt j p)
  rw [same_power h (Nat.mod_modEq _ _),same_power h (Nat.mod_modEq j _),e]

theorem wave (p : 0 < L) (h : IsPrimitiveRoot ξ L) (v : ¬ i ≡ j [MOD L]) :
    ∑ z ∈ range L, ((ξ^j)^z)⁻¹ * (ξ^i)^z = 0 := by
  have n : (ξ^j)⁻¹ * ξ^i ≠ 1 := by
    intro w
    exact v (power_same p h ((inv_mul_eq_one₀ (pow_ne_zero _ (h.ne_zero p.ne'))).mp w).symm)
  have l (d : ℕ) : (ξ^d)^L = 1 := by rw [←pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  simp only [←inv_pow (ξ^j),←mul_pow]
  have r : ((ξ^j)⁻¹ * ξ^i)^L = 1 := by rw [mul_pow,inv_pow,l,l,inv_one,mul_one]
  exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr r))).resolve_right
    (sub_ne_zero.mpr n)

theorem inv_wave (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (z : ℕ) (t : z ∈ range L) (f : ℕ → K) :
    ∑ n ∈ range L, (ξ^n)^z * coefficient L ξ f n = (L : K) * f z := by
  simp only [coefficient,mul_sum]
  rw [sum_comm,sum_eq_single_of_mem z t]
  · have g (n : ℕ) (_ : n ∈ range L) : (ξ^n)^z * (((ξ^n)^z)⁻¹ * f z) = f z := by
      rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (h.ne_zero p.ne'))),one_mul]
    rw [sum_congr rfl g,sum_const,card_range,nsmul_eq_mul]
  intro y m a
  have r : ¬ z ≡ y [MOD L] := fun e => a (e.eq_of_lt_of_lt (mem_range.mp t) (mem_range.mp m)).symm
  have b (n : ℕ) (_ : n ∈ range L) :
      (ξ^n)^z * (((ξ^n)^y)⁻¹ * f y) = ((ξ^y)^n)⁻¹ * (ξ^z)^n * f y := by
    rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm n z,Nat.mul_comm n y]
    ring
  rw [sum_congr rfl b,←sum_mul,wave p h r,zero_mul]

theorem frequency (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    {f : ℕ → K} (m : n ∈ range L) (w : f n ≠ 0) : ∃ r, coefficient L ξ f r ≠ 0 := by
  have z := (inv_wave p h n m f).trans_ne (mul_ne_zero (invertible_length h p) w)
  obtain ⟨r,_,t⟩ := exists_ne_zero_of_sum_ne_zero z
  exact ⟨r,right_ne_zero_of_mul t⟩


theorem step_frequency (h : ξ ≠ 0) {f : ℕ → K}
    (m : coefficient L ξ f r ≠ 0) (e : ∀ z ∈ range L, f z ≠ 0 → (ξ^i)^z = (ξ^i)^j) :
    coefficient L ξ f (r+i) ≠ 0 := by
  have g (z : ℕ) (u : z ∈ range L) :
      ((ξ^(r+i))^z)⁻¹ * f z = ((ξ^i)^j)⁻¹ * (((ξ^r)^z)⁻¹ * f z) := by
    by_cases w : f z = 0
    · simp [w]
    rw [pow_add,mul_pow,e z u w,mul_inv]
    ring
  rw [coefficient,sum_congr rfl g,←mul_sum]
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ h))) m

def residueProduct (L : ℕ) (ξ : K) (S : Mask) (t : ℕ → K) (z : ℕ) : K :=
  ∏ i ∈ S, (1 + (ξ^(L/i))^z * t i)

theorem residue_ne (h : ξ ≠ 0) {z : ℕ} :
    residueProduct L ξ S t z ≠ 0 ↔ ∀ i ∈ S, t i ≠ letter L ξ z i := by
  rw [residueProduct,prod_ne_zero_iff]
  refine forall_congr' fun i => forall_congr' fun _ => not_congr ?_
  have w := pow_ne_zero z (pow_ne_zero (L/i) h)
  constructor
  · intro l
    apply mul_left_cancel₀ w
    rw [letter,mul_neg,mul_inv_cancel₀ w]
    exact (neg_eq_iff_add_eq_zero.mpr l).symm
  intro l
  rw [l,letter,mul_neg,mul_inv_cancel₀ w,add_neg_cancel]

end
end Erdos1189.Fibre
