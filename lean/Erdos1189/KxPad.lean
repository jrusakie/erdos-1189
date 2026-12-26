import Erdos1189.KxStretch
import Erdos1189.FhGrowth

/-! A stable supply of multiples even at the cut-off for small powers.
We use just one stretched optimal set, rather than a whole pool. -/
namespace Erdos1189.Sieved.Exterior
open Finset Filter Grid Shell Fixed
open scoped Classical
noncomputable section

def span (k : ℕ) := 10 * Fixed.cutoff k

private theorem cube_bound (n : ℕ) : n^3 ≤ 8*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : 4 ≤ n
    · have step := Nat.pow_le_pow_left (show 4*(n+1) ≤ 5*n by omega) 3
      rw [mul_pow, mul_pow] at step
      rw [pow_succ 2]
      norm_num at step
      omega
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with
        rfl | rfl | rfl | rfl <;> norm_num

theorem small_span : ∀ᶠ k : ℕ in atTop, 64 * (span k)^2 ≤ k := by
  filter_upwards [cutoff_large 51200,eventually_gt_atTop 0] with k h p
  have aux := Nat.mul_le_mul_right ((Fixed.cutoff k)^2) h
  have c := cube_bound (Fixed.cutoff k)
  have f : 2^(Fixed.cutoff k) ≤ k := Nat.pow_log_le_self _ p.ne'
  rw [←pow_succ',show 2 + 1 = (3:ℕ) by rfl] at aux
  rw [span,mul_pow]
  norm_num
  omega

variable {k z : ℕ}

theorem box (zp : 0 < z) (cheap : 64*z^2 ≤ k) (s : 64*(span k)^2 ≤ k) :
    z*(4*(2*(z+span k))) ≤ k ∧ z*(z+1) ≤ k := by
  have e : z*(4*(2*(z+span k))) ≤ k := by
    have d : 2*z*span k ≤ z^2+(span k)^2 := by
      have a : (0:ℤ) ≤ ((z:ℤ)-span k)^2 := sq_nonneg _
      exact_mod_cast (show (2:ℤ)*z*span k ≤ (z:ℤ)^2+(span k:ℤ)^2 by linarith only [a])
    nlinarith
  exact ⟨e,(Nat.mul_le_mul_left _ (by omega : z+1 ≤ 4*(2*(z+span k)))).trans e⟩

theorem pad : ∀ᶠ k : ℕ in atTop, ∀ z : ℕ, 0 < z → 64*z^2 ≤ k →
    ∃ W ⊆ finalStock k, Stable W ∧ W.card = 2*(z+span k) ∧ ∀ x ∈ W, z ∣ x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp final_range
  filter_upwards [small_span,cutoff_large (N+5),eventually_ge_atTop 5] with k s g l
  intro z zp cheap
  let t := 2*(z+span k)
  have tp : N ≤ t ∧ 5 ≤ t := by unfold t span; omega
  obtain ⟨A,h,c,e⟩ := (Dense.answer_least tp.2).1
  have high := Fo.height_upper tp.2 (hN t tp.1)
  have lim : k ≤ (erdos_1189.parts.ii.answer k).1 :=
    (Nat.le_succ k).trans (size_lower (Dense.answer_least l).1)
  obtain ⟨cap,py⟩ := box zp cheap s
  refine ⟨stretch z A,?_,stretch_stable h.1.1 (Profile.inside_irreducible h) zp
    (by rw [c]; unfold t; omega),(stretch_card zp A).trans c,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact stretch_price zp (py.trans lim) ((Nat.mul_le_mul_left _ high).trans
      (cap.trans lim)) (Hull.covers h e.2 hi)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact dvd_mul_right ..

end
end Erdos1189.Sieved.Exterior
