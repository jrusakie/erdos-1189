import Erdos1189.Linear
import Erdos1189.Weighted
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The *same* family has small height and a large reciprocal sum.
This gives a separate route to the known third answer. -/
namespace Erdos1189
open Finset Filter Asymptotics
noncomputable section

def reciprocals (S : Finset ℕ) : ℝ := ∑ m ∈ S, (m : ℝ)⁻¹

theorem reciprocals_mono {S T : Finset ℕ} (st : S ⊆ T) : reciprocals S ≤ reciprocals T :=
  sum_le_sum_of_subset_of_nonneg st fun _ _ _ => by positivity

theorem harmonic_real (n : ℕ) : (harmonic n : ℝ) = reciprocals (Icc 1 n) := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,reciprocals]

theorem reciprocal_upper {S : Finset ℕ} {k : ℕ} (legal : ∀ i ∈ S, 1 < i)
    (cnt : S.card ≤ k) (pos : 0 < k) : reciprocals S ≤ 2 + Real.log k := by
  let B := S ∩ Icc 1 k
  have sm : reciprocals B ≤ 1 + Real.log k :=
    (reciprocals_mono inter_subset_right).trans ((harmonic_real k).symm.le.trans
      (harmonic_le_one_add_log k))
  have large (m) (hm : m ∈ S \ B) : (m : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := by
    obtain ⟨h,lt⟩ := mem_sdiff.mp hm
    have le : k ≤ m := le_of_not_gt fun h' => lt
      (mem_inter.mpr ⟨h,mem_Icc.mpr ⟨(legal m h).le,h'.le⟩⟩)
    simpa only [one_div] using one_div_le_one_div_of_le
      (show (0:ℝ) < k by exact_mod_cast pos) (show (k:ℝ) ≤ m by exact_mod_cast le)
  have tail : reciprocals (S \ B) ≤ 1 := by
    have cn := (card_le_card (sdiff_subset (s:=S) (t:=B))).trans cnt
    calc
      _ ≤ ∑ _m ∈ S \ B, (k : ℝ)⁻¹ := sum_le_sum large
      _ = ((S \ B).card : ℝ) * (k : ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (k : ℝ) * (k : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cn) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have h : reciprocals (S \ B) + reciprocals B = reciprocals S :=
    sum_sdiff (show B ⊆ S from inter_subset_left)
  linarith

namespace Supply

theorem reciprocal_band {n : ℕ} (hn : Rich n) :
    1 ≤ 4800 * reciprocals (band n 2) := by
  let N := n^3
  have pos : 0 < N := pow_pos hn.positive _
  have floor (p) (hp : p ∈ band n 2) :
      (↑(N/p) : ℝ) ≤ (N:ℝ) * (p:ℝ)⁻¹ := by
    have h := (mem_band.mp hp).1.pos
    rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast h)]
    exact_mod_cast Nat.div_mul_le_self N p
  have mass : (N:ℝ) ≤ 4800 * ∑ p ∈ band n 2, (↑(N/p) : ℝ) := by
    exact_mod_cast hn.mass 2 N (by decide) (by decide) le_rfl
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast pos)
  rw [mul_one,mul_left_comm,reciprocals,mul_sum]
  exact mass.trans (mul_le_mul_of_nonneg_left (sum_le_sum floor) (by norm_num))

theorem low_reciprocals {n : ℕ} (hn : Rich n) :
    Real.log n ≤ 4800 * reciprocals (Low.base (n^39)) := by
  let C := (band n 2) ×ˢ Icc 1 n
  let m (z : ℕ × ℕ) := z.1*z.2
  have cell (z) (hz : z ∈ C) : Low.Being (n^39) (m z) z.1 := by
    obtain ⟨hp,hi⟩ := mem_product.mp hz
    obtain ⟨pr,lo,hi'⟩ := mem_band.mp hp
    obtain ⟨ip,il⟩ := mem_Icc.mp hi
    have hn' := Nat.le_self_pow (by decide : 2 ≠ 0) n
    exact ⟨pr,0,z.2,by rw [pow_one]; exact hi'.trans (hn.pow (by decide)),
      ip,(il.trans hn').trans_lt lo,by simp [m]⟩
  have sub : C.image m ⊆ Low.base (n^39) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact Low.mem_base.mpr ⟨_,cell z hz⟩
  have inj : Set.InjOn m ↑C := by
    rintro ⟨p,i⟩ h₁ ⟨q,j⟩ h₂ e
    have a := cell _ h₁
    have b := cell _ h₂
    have pe : p = q := by
      rw [e] at a
      exact le_antisymm (Low.largest b a.1 (Low.first a)) (Low.largest a b.1 (Low.first b))
    subst q
    rw [Nat.mul_left_cancel a.1.pos (show p*i = p*j from e)]
  have eq : reciprocals (C.image m) = reciprocals (band n 2) * (harmonic n : ℝ) := by
    rw [harmonic_real]
    unfold reciprocals C
    rw [sum_image inj,sum_product,sum_mul_sum]
    simp [m,mul_comm]
  have np := hn.positive
  have pos : 0 ≤ (harmonic n : ℝ) := by
    rw [harmonic_real,reciprocals]
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ Real.log ↑(n+1) := Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    _ ≤ (harmonic n : ℝ) := log_add_one_le_harmonic n
    _ ≤ 4800 * reciprocals (C.image m) := by
      rw [eq,← mul_assoc]
      exact le_mul_of_one_le_left pos (reciprocal_band hn)
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocals_mono sub) (by norm_num)

theorem joint : ∃ C K : ℕ, ∀ k ≥ K, ∃ S, IsIrreducibleCoveringSet S ∧ S.card = k ∧
    (∀ m ∈ S, m ≤ C*k) ∧ Real.log k ≤ 960000 * reciprocals S := by
  obtain ⟨K,h⟩ := scales
  refine ⟨9600*ratio,K,fun k hk => ?_⟩
  obtain ⟨n,hn,lo,hi,lim⟩ := h k hk
  obtain ⟨S,si,sc,sub,sb⟩ := finite_construction hn lo hi
  refine ⟨S,si,sc,fun m hm => ?_,?_⟩
  · rw [mul_assoc]
    exact (sb m hm).trans (Nat.mul_le_mul_left _ lim)
  have pos := (pow_pos hn.positive _).trans_le lo
  have upper : k ≤ n^200 := (Nat.le_mul_of_pos_left k (by decide : 0 < 40000^2)).trans hi
  have lg := Real.log_le_log (show (0:ℝ) < k by positivity)
    (show (k : ℝ) ≤ (n:ℝ)^200 by exact_mod_cast upper)
  rw [Real.log_pow] at lg
  norm_num at lg
  linarith only [lg,low_reciprocals hn,reciprocals_mono sub]

end Supply

def values (k : ℕ) := {s : ℝ | ∃ S, IsIrreducibleCoveringSet S ∧ S.card = k ∧ s = reciprocals S}

theorem greatest_reciprocal {k : ℕ} (hk : 5 ≤ k) :
    IsGreatest (values k) (maxReciprocalSum k) := by
  obtain ⟨S,hS,cS⟩ := (admissible_size k).mpr hk
  have hn : (catalogue k (bound k)).Nonempty := ⟨S,mem_full.mpr ⟨hS,cS⟩⟩
  obtain ⟨T,ht,largest⟩ := exists_max_image _ reciprocals hn
  have g : IsGreatest (values k) (reciprocals T) := by
    refine ⟨⟨T,(mem_full.mp ht).1,(mem_full.mp ht).2,rfl⟩,?_⟩
    rintro _ ⟨U,hu,cu,rfl⟩
    exact largest U (mem_full.mpr ⟨hu,cu⟩)
  change IsGreatest _ (sSup (values k))
  rwa [g.csSup_eq]

theorem reciprocal_bounds : ∀ᶠ k : ℕ in atTop,
    Real.log k ≤ 960000 * maxReciprocalSum k ∧ maxReciprocalSum k ≤ 3 * Real.log k := by
  obtain ⟨C,K,build⟩ := Supply.joint
  have lim : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 5,
    lim.eventually (eventually_ge_atTop 1)] with k hK hk hlog
  obtain ⟨S,si,sc,_,sr⟩ := build k hK
  have great := greatest_reciprocal hk
  obtain ⟨T,ti,tc,te⟩ := great.1
  constructor
  · exact sr.trans (mul_le_mul_of_nonneg_left (great.2 ⟨S,si,sc,rfl⟩) (by norm_num))
  · exact te.le.trans ((reciprocal_upper ti.1.1 tc.le (by omega)).trans (by linarith))

noncomputable def erdos_1189.parts.iii.answer : ℕ → ℝ := fun k ↦ Real.log (k : ℝ)

theorem erdos_1189.parts.iii :
    maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer := by
  unfold erdos_1189.parts.iii.answer
  constructor
  · apply IsBigO.of_bound 3
    filter_upwards [reciprocal_bounds,eventually_ge_atTop 1] with k hb hk
    have nonneg := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
    have pos : 0 ≤ maxReciprocalSum k := by linarith [hb.1]
    simp only [Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg nonneg]
    exact hb.2
  · apply IsBigO.of_bound 960000
    filter_upwards [reciprocal_bounds,eventually_ge_atTop 1] with k hb hk
    have nonneg := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
    have pos : 0 ≤ maxReciprocalSum k := by linarith [hb.1]
    simp only [Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg nonneg]
    exact hb.1

end
end Erdos1189
