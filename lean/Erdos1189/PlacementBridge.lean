import Erdos1189.PlacementLadder
/-! A multiplication rule for any two rows sharing a divisor. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


variable {P Q : ℕ → Index} {ρ : Index → Index → K} {q : Placement L k U}

def bridge (ρ : Index → Index → K) (P Q : ℕ → Index) (i j m n : ℕ) :=
  ρ (P m + Q 0) (Q n + P 0) * edgeProduct ρ Q j n / edgeProduct ρ P i m

theorem single_nonzero (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (q : Placement L k U) (w : i ∈ U) :
    sample L ξ q (step i 1) ≠ 0 :=
  sample_ne a p h q (by rw [step_support Nat.one_pos]; exact singleton_subset_iff.mpr w)

theorem bridge_value (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (u : Ladder L U i P) (v : Ladder L U j Q) (w : i ∈ U) (z : j ∈ U)
    (e : Known L ξ q ρ) (r : m * (L/i) = n * (L/j)) :
    bridge ρ P Q i j m n = sample L ξ q (step i 1)^m / sample L ξ q (step j 1)^n := by
  have t := (telescope a p h u w e m).trans_ne (sample_ne a p h q (u.sub m))
  have b := (telescope a p h v z e n).trans_ne (sample_ne a p h q (v.sub n))
  have tm := left_ne_zero_of_mul (left_ne_zero_of_mul t)
  have bn := left_ne_zero_of_mul (left_ne_zero_of_mul b)
  have s := sample_ne a p h q (u.sub 0)
  have y := sample_ne a p h q (v.sub 0)
  have l := single_nonzero a p h q z
  rw [bridge,e _ _ (meet u v r),symbol,sample_add,sample_add,
    ←telescope a p h u w e m,←telescope a p h v z e n]
  field_simp

theorem meet_divisor (w : i ∣ L) (t : d ∣ i) :
    i / d * (L/i) = L/d := by
  rw [mul_comm,←Nat.mul_div_assoc _ t,Nat.div_mul_cancel w]

theorem single_value (a : U.card = k)
    (w : i ∣ L) (m : i ∈ U) (q : Placement L k U) (t : d ∣ i) :
    sample L ξ q (step i 1) ^ (i/d) =
      (-1 : K) ^ (i/d) * ((ξ^(L/d)) ^ q.val.2 i)⁻¹ := by
  rw [sample,all_active a,weight_step m,glyph,ite_eq_left m,letter,neg_eq_neg_one_mul,
    mul_pow,inv_pow,←pow_mul,mul_comm (q.val.2 i),pow_mul,←pow_mul (n:=i/d),
    mul_comm (L/i),meet_divisor w t]


def recover (ρ : Index → Index → K) (P Q : ℕ → Index) (i j d : ℕ) :=
  bridge ρ P Q i j (i/d) (j/d) * (-1 : K) ^ (j/d) / (-1 : K) ^ (i/d)

theorem read_difference (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (r : ∀ i ∈ U, i ∣ L)
    (u : Ladder L U i P) (v : Ladder L U j Q) (w : i ∈ U) (z : j ∈ U)
    (e : Known L ξ q ρ) (t : d ∣ i) (l : d ∣ j) :
    recover ρ P Q i j d = (ξ^(L/d)) ^ q.val.2 j / (ξ^(L/d)) ^ q.val.2 i := by
  have b := h.ne_zero p.ne'
  rw [recover,bridge_value a p h u v w z e
    ((meet_divisor (r i w) t).trans (meet_divisor (r j z) l).symm),
    single_value a (r _ w) w _ t,single_value a (r _ z) z _ l]
  field_simp

theorem internal (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (f : First (Phase.marks L ξ) k U) (a : U.card = k)
    (q : Placement L k U) (w : i ∈ U) : ∃ P, Ladder L U i P := by
  have e := all_active a q
  have t := (writePoint v p h q).property
  have l := ladder p h f t (i:=i) (by change i ∈ q.val.1; rwa [e])
  change ∃ P, Ladder L q.val.1 i P at l
  rwa [e] at l

end
end Erdos1189.Fibre
