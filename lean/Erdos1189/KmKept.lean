import Erdos1189.KmBand

/-! Rounding the length of the band to a perfect power, followed by rounding
each retained quota. The reserve factor cancels the upper relative error. -/
namespace Erdos1189.Dense.Km.Large
open Finset Filter Real Early
open scoped Classical
noncomputable section

variable {d n i : ℕ} {v : BandSet} (h : Large d n)
include h

theorem jpos : 0 < 600*d := by have := h.pos; omega

theorem kept_sub (i : ℕ) : kept (600*d) n i ⊆ band n i :=
  first_subset (base_pow h.jpos n i)

theorem base_big (hi : 2 ≤ i) (t : i ≤ 300*d) :
    d^5 ≤ baseSize (600*d) n i :=
  (Nat.le_nthRoot_iff h.jpos.ne').mpr
    (h.powers.trans ((Nat.le_self_pow (by omega : i-1 ≠ 0) n).trans (h.band_many (by omega) t)))

theorem grid (hi : 2 ≤ i) (t : i ≤ 300*d) :
    (kept (600*d) n i).card = baseSize (600*d) n i ^ (600*d) ∧
    0 < baseSize (600*d) n i ∧ baseSize (600*d) n i ≤ n :=
  ⟨first_card (base_pow h.jpos n i), (pow_pos h.pos 5).trans_le (h.base_big hi t),
    base_le (by have := h.pos; omega) h.npos⟩

theorem root_ratio {m : ℕ} (hm : d^5 ≤ m) :
    1-delta d ≤ ((m:ℝ) / ((m:ℝ)+1))^(600*d) := by
  have v := h.rpos
  have e : ((600*d:ℕ):ℝ) * ((m:ℝ)+1)⁻¹ ≤ delta d := by
    have q : 600*(d:ℝ)^4 ≤ m := by
      exact_mod_cast (show 600*d^4 ≤ m from
        (Nat.mul_le_mul_right (d^4) (show 600 ≤ d from le_trans (by decide) h.ge)).trans
          ((pow_succ' d 4).symm.le.trans hm))
    rw [delta,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith only [q]
  have z := bernoulli (show 0 ≤ ((m:ℝ)+1)⁻¹ by positivity)
    (inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) m])) (600*d)
  refine (sub_le_sub_left e 1).trans (z.trans_eq ?_)
  congr 1
  field_simp
  ring

theorem selected (hi : 2 ≤ i) (t : i ≤ 300*d) :
    (1-delta d)^2 * mass i ≤ total (kept (600*d) n i) ∧
    total (kept (600*d) n i) ≤ (1+delta d)*mass i := by
  obtain ⟨l,r⟩ := h.full (by omega) t
  refine ⟨?_,(total_upper (base_pow h.jpos n i)).trans r⟩
  rw [sq,mul_assoc]
  refine le_trans ?_ (kept_lower h.jpos n i)
  exact (mul_le_mul_of_nonneg_left l (by linarith only [h.delta_small])).trans
    (mul_le_mul_of_nonneg_right (h.root_ratio (h.base_big hi t)) (total_nn _))

theorem average (hi : 2 ≤ i) (t : i ≤ 300*d) :
    total (kept (600*d) n i) ≤ 2 := by
  refine (h.selected hi t).2.trans ?_
  have a : 0 ≤ 1+delta d := add_nonneg zero_le_one (delta_nn _)
  exact (mul_le_of_le_one_right a (mass_le_one (by omega))).trans (by linarith only [h.delta_small])

theorem axis (hi : 2 ≤ i) (t : i ≤ 300*d) (hu : i+2 ≤ splitExp d v i) :
    (1-4*delta d)*mass i ≤
      ((∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(splitExp d v i) ∧
    ((∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(splitExp d v i) ≤
      mass i := by
  have hb : 2 ≤ d^3 :=
    (show 2 ≤ d from le_trans (by decide) h.ge).trans (Nat.le_self_pow (by decide) _)
  have c := Dl.cap_bounds (h.kept_sub i) h.nlarge hb hu
  rw [show ratio (d^3) = 1-delta d by rw [ratio,Nat.cast_pow,one_div,delta]] at c
  obtain ⟨l,r⟩ := h.selected hi t
  have p := (mass_positive (by omega : 0 < i)).le
  have w : 0 ≤ 1-delta d := by linarith only [h.delta_small]
  constructor
  · have z := bernoulli (delta_nn d) (by linarith only [h.delta_small]) 3
    rw [Nat.cast_ofNat] at z
    refine le_trans ?_ c.1
    have e := mul_le_mul_of_nonneg_left l w
    have f := mul_le_mul_of_nonneg_right z p
    have g := h.cap_error (by omega) t
    unfold total at e
    linarith only [e,f,g]
  · refine c.2.trans ((mul_le_mul_of_nonneg_left r w).trans ?_)
    rw [←mul_assoc]
    exact mul_le_of_le_one_left p (by linarith only [sq_nonneg (delta d)])

end
end Erdos1189.Dense.Km.Large
