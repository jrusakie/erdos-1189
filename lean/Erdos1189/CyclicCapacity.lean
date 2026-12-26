import Erdos1189.CyclicProjection
/-! A capacity relaxation produces a left relation in characteristic p at every depth. -/
namespace Erdos1189.Camino
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r z p q : ℕ} {a f : ℕ → ℕ} {U X Y : Finset ℕ}
    {u : List ℕ} {b c : Index} {ξ : K} {C : Col}

def benefit (p q m : ℕ) (f a : ℕ → ℕ) (z i : ℕ) :=
  if q ∣ (q*m/i)*(z+a i) then p^(f i) else 0

def mass (p q m : ℕ) (f a : ℕ → ℕ) (U : Finset ℕ) :=
  (∀ i ∈ U, p^(f i) ∣ q*m/i) ∧
  ∀ z ∈ range q, m ≤ ∑ i ∈ U, benefit p q m f a z i

def scale (L : ℕ) (a : ℕ → ℕ) (ξ : K) (i : ℕ) := -(ξ ^ (L/i)) ^ a i

theorem token_step (L m : ℕ) (a : ℕ → ℕ) (ξ : K) (z i : ℕ) :
    1 + token L m (scale L a ξ) ξ z (step i 1) =
      1 - ξ^((L/i)*(z+a i)) • (stepOne K m ^ (L/i)) := by
  rw [token,mono_step,scale,load_step,mul_neg,neg_smul,←pow_add,←pow_mul,sub_eq_add_neg]

variable [Fact p.Prime]

theorem parcel [CharP K p] (h : IsPrimitiveRoot ξ q) (y : p^(f i) ∣ q*m/i)
    (a : ℕ → ℕ) (z : ℕ) :
    (1-stepOne K m)^(benefit p q m f a z i) ∣
      1 + token (q*m) m (scale (q*m) a ξ) ξ z (step i 1) := by
  rw [token_step,benefit]
  split
  next v =>
    rw [(h.pow_eq_one_iff_dvd _).mpr v,one_smul]
    exact vanishes K m y
  simp

theorem wasted [CharP K p] (h : IsPrimitiveRoot ξ q) (w : mass p q (p^n) f a U)
    (j : z ∈ range q) :
    (∏ i ∈ U, (1 + token (q*p^n) (p^n) (scale (q*p^n) a ξ) ξ z (step i 1))) = 0 := by
  have g : (1-stepOne K (p^n))^(p^n) ∣
      (∏ i ∈ U, (1 + token (q*p^n) (p^n) (scale (q*p^n) a ξ) ξ z (step i 1))) := by
    refine dvd_trans (pow_dvd_pow _ (w.2 z j)) ?_
    rw [←prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun i e => parcel h (w.1 i e) a z
  rwa [kills K,zero_dvd_iff] at g

theorem spurious [CharP K p] (h : IsPrimitiveRoot ξ q) (u₀ : 0 < q) (c : q.Coprime (p^n))
    (d : u.Nodup) (t : u.toFinset.card ≤ k)
    (w : mass p q (p^n) f a u.toFinset) (r : ℕ) :
    Row.outsideSpan K (q*p^n) 0 (Phase.matrix (q*p^n) k r u) := by
  let L := q*p^n
  let v := scale L a ξ
  have l : space K ↥(range L) (Phase.matrix L k r u) ≤
      LinearMap.ker (atBalance v ↥(range L)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨C,m,rfl⟩
    obtain ⟨b,e,rfl⟩ := List.mem_map.mp m
    apply LinearMap.mem_ker.mpr
    apply (mul_eq_zero_iff_left (Phase.invertible_length h u₀)).mp
    rw [← sum_balance h c v]
    refine sum_eq_zero fun z j => ?_
    rw [lift_cube _ _ (token_add L (p^n) v ξ z) t ((mem_box d).mp e).1.1 Subset.rfl d,
      wasted h w j,zero_mul,map_zero]
  intro y
  have e := LinearMap.mem_ker.mp (l y)
  rw [at_cell,mono_zero] at e
  exact one_ne_zero e

end
end Erdos1189.Camino
