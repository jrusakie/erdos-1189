import Erdos1189.ShadowLines
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Equality of the moving characters along each high line. -/
variable [NeZero p] {t : ↥U → ZMod p} {a : ℕ → ℕ} {z : ℕ}

theorem stride (h : IsPrimitiveRoot ξ L) (v : L ∣ z*p) (i : ↥U) (n : ℕ) :
    ξ ^ (z*(move L t i (n+1)).val) * (ξ ^ (L/i.val)) ^ z =
    ξ ^ (z*(move L t i n).val) := by
  have b : (move L t i (n+1)).val + L/i.val ≡ (move L t i n).val [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    simp only [move,Nat.cast_add,Nat.cast_one]
    ring
  have r := ((b.mul_left' z).of_dvd v)
  rw [←pow_mul,←pow_add,mul_comm (L/i.val) z,←mul_add]
  conv_lhs => rw [← pow_mod_orderOf, ←h.eq_orderOf, show _ = _ from r]
  rw [h.eq_orderOf,pow_mod_orderOf]

theorem high_step (pL : L ≠ 0) (h : IsPrimitiveRoot ξ L) (q : distinct t) (w : walks L t r)
    (a : ℕ → ℕ) (z : ℕ) (i : ↥U) (m : t i ≠ 0) (n : ℕ) (b : n ≤ r) :
    coordinates L t a ξ i (n+1) ⬝ᵥ witness L t a ξ z =
    letter L ξ z i.val * (coordinates L t a ξ i n ⬝ᵥ witness L t a ξ z) := by
  obtain ⟨j,f⟩ := w _ m n (by omega)
  obtain ⟨l,g⟩ := w _ m (n+1) (by omega)
  rw [high_dot L t a ξ q m _ g,high_dot L t a ξ q m _ f]
  simp only [witness,ite_eq_right f.2,ite_eq_right g.2]
  rw [f.1,g.1]
  by_cases v : L ∣ z*p
  · rw [ite_eq_left v,ite_eq_left v,← stride (t:=t) h v i n,letter,pow_succ]
    have s := pow_ne_zero z (pow_ne_zero (L/i.val) (h.ne_zero pL))
    field_simp
  simp [v]

theorem compatible (h : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (q : distinct t) (w : walks (period U) t r) (y : punctured (period U) t a) :
    shadows (coordinates (period U) t a ξ) (marks (period U) ξ) r := by
  have j := Nat.pos_of_ne_zero (period_ne v)
  intro z
  refine ⟨witness (period U) t a ξ z.val,witness_ne _ _ _ y (h.ne_zero j.ne') _,?_⟩
  intro i n b
  by_cases m : t i = 0
  · rw [low_dot _ _ _ ξ m,low_dot _ _ _ ξ m]
    simp only [witness,ite_eq_left m,Phase.marks]
    by_cases f : z.val ≡ a i.val [MOD i.val]
    · have l := divides_period i.property
      rw [←letter_mod (z:=z.val) h j l,show z.val % i.val = _ from f,
        letter_mod h j l,pow_succ',mul_assoc]
    simp [f]
  exact high_step j.ne' h q w a _ i m n b

end
end Erdos1189.Barrier
