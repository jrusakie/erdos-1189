import Erdos1189.LsBroad
import Erdos1189.LcCount

/-! Compare the whole traversal, with tried and rejected prefixes,
against a generating collection on any one irreducible support. -/
namespace Erdos1189.Sieved.Meter.Symmetry
open Finset Grid Fixed Filter Transport Direct
open scoped Classical

private theorem squeeze {b C K V L k : ℕ} (p : 0 < b) (l : 0 < k)
    (a : (total k * (L * 2^(K*C))^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b)
    (t : (k+1).factorial ≤ V * 2^(K*(C*k))) :
    (total k * L^k)^b * (Nat.log 2 k)^k < V^b := by
  have f : k.factorial < (k+1).factorial := by
    rw [Nat.factorial_succ]
    exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (((2^(K*C))^k)^b))
  have h := a.trans_lt ((Nat.pow_lt_pow_left f p.ne').trans_le (Nat.pow_le_pow_left t _))
  rw [mul_pow L,←mul_assoc,mul_pow (total k * L^k),mul_right_comm,
    ← mul_assoc K C,pow_mul 2 (K*C),mul_pow V] at h
  exact h

theorem compare :
    ∃ b : ℕ, 0 < b ∧ ∀ C L : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ D : Mask, IsIrreducibleCoveringSet D → D.card = k → (∀ d ∈ D, d ≤ C*k) →
      ∀ R, Generates D R → (total k * L^k)^b * (Nat.log 2 k)^k < R.card^b := by
  obtain ⟨K,h⟩ := factorial_bound
  obtain ⟨n,g⟩ := eventually_atTop.1 h
  obtain ⟨b,p,e⟩ := saving
  refine ⟨b,p,fun C L => ?_⟩
  filter_upwards [e (L * 2^(K*(C+1))),eventually_ge_atTop n,eventually_gt_atTop 0]
    with k a j l
  intro D v w s R t
  have u := g ((C+1)*k) (j.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) D v
    (fun d m => (s d m).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) R t
  rw [w] at u
  exact squeeze p l a u

theorem on_minimizers :
    ∃ b : ℕ, 0 < b ∧ ∀ L : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ D : Mask, IsIrreducibleCoveringSet D → D.card = k →
      IsLeast (largestModulus k) (height D) →
      ∀ R, Generates D R → (total k * L^k)^b * (Nat.log 2 k)^k < R.card^b := by
  obtain ⟨b,p,g⟩ := compare
  refine ⟨b,p,fun L => ?_⟩
  filter_upwards [g 4 L,final_range,eventually_ge_atTop 5] with k a f l
  intro D v w z R t
  apply a D v w _ R t
  intro d m
  have u : d ≤ height D := Finset.le_sup (f:=id) m
  exact u.trans ((z.2 (Dense.answer_least l).1).trans (Fo.height_upper l f))

end Erdos1189.Sieved.Meter.Symmetry
