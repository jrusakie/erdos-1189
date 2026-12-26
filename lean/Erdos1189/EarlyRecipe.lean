import Erdos1189.EarlyComplete
/-! An integer certificate for reading one relative residue. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

variable {D : Finset (Direction E)} {w : Direction E → ℕ} {f : Choice}

def numerator (t : Direction E) := t.val.1
def denominator (t : Direction E) := t.val.2

def total (L : ℕ) (D : Finset (Direction E)) (w : Direction E → ℕ)
    (s : Direction E → Index) (i : ℕ) :=
  ∑ t ∈ D, (L/i) * s t i * w t

def realizes (U : Mask) (L h j d : ℕ) (D : Finset (Direction E)) (w : Direction E → ℕ) :=
  ∀ i ∈ U, total L D w denominator i + step h (L/d) i ≡
    total L D w numerator i + step j (L/d) i [MOD L]

def clean (U : Mask) (t : Direction E) (x : K) :=
  x * (-1:K)^(∑ i ∈ U, denominator t i) / (-1:K)^(∑ i ∈ U, numerator t i)

def reading (U : Mask) (D : Finset (Direction E)) (w : Direction E → ℕ) (ρ : Direction E → K) :=
  ∏ t ∈ D, (clean U t (ρ t))^(w t)

theorem clean_code (a : U.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (r : equalWeight L U E) (q : Placement L k U) (t : Direction E) :
    clean U t (code E ξ q t) = ξ^(pitch L U q.val.2 (denominator t)) /
      ξ^(pitch L U q.val.2 (numerator t)) := by
  obtain ⟨b,c,_⟩ := r _ _ t.property
  have v := η.ne_zero p.ne'
  rw [clean,code,symbol,pitch_value a b,pitch_value a c,numerator,denominator]
  field_simp

theorem aggregate (s : Direction E → Index) (D : Finset (Direction E)) (w : Direction E → ℕ)
    (L : ℕ) (U : Mask) (f : Choice) (ξ : K) :
    ∏ t ∈ D, (ξ^pitch L U f (s t))^(w t) = ∏ i ∈ U, (ξ^total L D w s i)^(f i) := by
  simp only [←pow_mul,prod_pow_eq_pow_sum,pitch,total,sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem point_factor (U : Mask) (f : Choice) (ξ : K) (z : ℕ → ℕ) (n : ℕ) (v : h ∈ U) :
    ∏ i ∈ U, (ξ^(z i + step h n i))^(f i) = (∏ i ∈ U, (ξ^(z i))^(f i)) * (ξ^n)^(f h) := by
  simp only [pow_add,mul_pow,prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem h v]
  · simp [step]
  intro i _ g
  simp [step,Ne.symm g]

theorem extracted (a : U.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (r : equalWeight L U E) (q : Placement L k U) (l : h ∈ U) (t : j ∈ U)
    (v : realizes U L h j d D w) :
    reading U D w (code E ξ q) = (ξ^(L/d))^(q.val.2 j) / (ξ^(L/d))^(q.val.2 h) := by
  have z := η.ne_zero p.ne'
  simp only [reading,clean_code a p η r q,div_pow,prod_div_distrib,aggregate]
  apply (div_eq_div_iff (by exact prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (pow_ne_zero _ z))
    (pow_ne_zero _ (pow_ne_zero _ z))).mpr
  rw [mul_comm ((ξ^(L/d))^(q.val.2 j)),←point_factor _ _ _ _ _ l,←point_factor _ _ _ _ _ t]
  exact prod_congr rfl (fun i m => by rw [same_power η (v i m)])

end
end Erdos1189.Spectral
