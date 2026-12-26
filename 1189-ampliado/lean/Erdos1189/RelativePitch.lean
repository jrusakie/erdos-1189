import Erdos1189.AnchorLift
/-! Remove the signs of the letters. Equal observed symbols then
give a system of linear congruences, including signs of exponents. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

def pitch (L : ℕ) (U : Mask) (f : Choice) (b : Index) :=
  ∑ i ∈ U, (L/i)*f i*b i

theorem pitch_delta (L : ℕ) (U : Mask) (f g : Choice) (b : Index) :
    dot U b (weighted L (fun i => (f i:ℤ)-(g i:ℤ))) =
    (pitch L U f b : ℤ) - pitch L U g b := by
  simp only [dot,weighted,pitch,Nat.cast_sum,Nat.cast_mul,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem pitch_value (a : U.card = k) (s : b.support ⊆ U) (t : Placement L k U) :
    sample L ξ t b = (-1 : K)^(∑ i ∈ U, b i) / ξ^(pitch L U t.val.2 b) := by
  rw [sample,all_active a,Span.weight,ite_eq_left s,pitch,←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,
    ←prod_div_distrib]
  refine prod_congr rfl (fun i m => ?_)
  rw [glyph,ite_eq_left m,letter,neg_eq_neg_one_mul,mul_pow,inv_pow,←pow_mul,←pow_mul,
    div_eq_mul_inv,mul_assoc (L/i)]

theorem same_pitch (a : U.card = k) (l : 0 < L) (η : IsPrimitiveRoot ξ L)
    (s : b.support ⊆ U) (t : c.support ⊆ U)
    {A B : Placement L k U} (e : symbol L ξ A b c = symbol L ξ B b c) :
    pitch L U A.val.2 c + pitch L U B.val.2 b ≡
      pitch L U B.val.2 c + pitch L U A.val.2 b [MOD L] := by
  have v := η.ne_zero l.ne'
  rw [symbol,symbol,pitch_value a s,pitch_value a s,pitch_value a t,pitch_value a t] at e
  apply power_same l η
  rw [pow_add,pow_add]
  field_simp at e
  exact e.trans (mul_comm _ _)

theorem separate (a : U.card = k) (l : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (f : equalWeight L U E) (w : detects U L E)
    {A B : Placement L k U}
    (e : ∀ b c, E b c → symbol L ξ A b c = symbol L ξ B b c) :
    Quot.mk Related A = Quot.mk Related B := by
  let z := fun i => (A.val.2 i : ℤ) - (B.val.2 i : ℤ)
  have r : blind U E L (weighted L z) := by
    intro b c m
    obtain ⟨s,t,_⟩ := f b c m
    have d := (Int.natCast_modEq_iff.mpr (same_pitch a l η s t (e _ _ m))).dvd
    unfold z
    rw [pitch_delta,pitch_delta]
    simp only [Nat.cast_add] at d
    convert d using 1
    ring
  have e : Deltas U A.val.2 B.val.2 := by
    intro i p j q d x y
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd,Nat.cast_add,Nat.cast_add]
    convert relative l v f r w p q x y using 1
    unfold z
    ring
  have j := A.property.regular
  have g := B.property.regular
  have o := B.property.off
  rw [all_active a] at j g o
  obtain ⟨n,t,y⟩ := translate l v j g o e
  exact Quot.sound ⟨n,t,(all_active a B).trans (all_active a A).symm,by rwa [all_active a]⟩

end
end Erdos1189.Spectral
