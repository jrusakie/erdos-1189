import Erdos1189.DmReserve

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Thin the grid without losing the reserved pairs. -/

variable {V : Pattern}

theorem box_range (d : 0 < D) (l : 200*D ≤ i) (t : i < 300*D) :
    (300*(D:ℝ))⁻¹ ≤ mass i ∧ mass i ≤ (200*(D:ℝ))⁻¹ := by
  have p := lt_of_lt_of_le (by positivity : 0 < 200*D) l
  have g : (i:ℝ)+1 ≤ 300*D := by exact_mod_cast (show i + 1 ≤ 300*D from t)
  exact ⟨(inv_anti₀ (by positivity) g).trans (mass_bounds p).1,
    (mass_bounds p).2.trans (inv_anti₀ (by positivity) (by exact_mod_cast l))⟩

theorem reserve_range (d : 0 < D) (u : v ∈ reserve D) :
    ((300*(D:ℝ))⁻¹)^2 ≤ weight v ∧ weight v ≤ ((200*(D:ℝ))⁻¹)^2 := by
  obtain ⟨z,m,rfl⟩ := mem_image.mp u
  have q := mem_box.mp m
  have t := box_range (i:=z.1) d (by omega) (by omega)
  have f := box_range (i:=z.2) d (by omega) (by omega)
  have e : z.1 ∉ ({z.2} : Finset ℕ) := by simpa using (strict_box m).ne
  rw [weight,both,prod_insert e,prod_singleton,sq,sq]
  exact ⟨mul_le_mul t.1 f.1 (by positivity) (mass_nn (by omega)),
    mul_le_mul t.2 f.2 (mass_nn (by omega)) (by positivity)⟩

theorem reserve_lower (d : 0 < D) :
    (1:ℝ)/100000 ≤ ∑ v ∈ reserve D, weight v := by
  have e := sum_le_sum (s:=reserve D) (fun v m => (reserve_range d m).1)
  rw [sum_const,reserve_card,nsmul_eq_mul] at e
  push_cast at e
  refine le_trans ?_ e
  field_simp
  norm_num

theorem reserve_upper (d : 0 < D) :
    (∑ v ∈ reserve D, weight v) ≤ 1 - log 2 := by
  have e := sum_le_sum (s:=reserve D) (fun v m => (reserve_range d m).2)
  rw [sum_const,reserve_card,nsmul_eq_mul] at e
  push_cast at e
  refine e.trans (le_trans ?_ (by linarith only [log_two_small] : (1:ℝ)/400 ≤ 1 - log 2))
  field_simp
  norm_num

def choices (B D : ℕ) :=
  (deck B D).powerset.filter fun V => reserve D ⊆ V ∧ (∑ v ∈ V, weight v) ≤ 1 - log 2

theorem thin (t : 100 ≤ B) (d : B ≤ D) {ε : ℝ} (g : (B:ℝ)⁻¹ ≤ ε)
    (u : 1 - log 2 - ε ≤ ∑ v ∈ deck B D, weight v) :
    ∃ V, Abundant ε D V := by
  have y : 0 < B := by omega
  have w : 0 < D := by omega
  have p : reserve D ∈ choices B D :=
    mem_filter.mpr ⟨mem_powerset.mpr (reserve_sub d (t.trans d)),Subset.rfl,reserve_upper w⟩
  obtain ⟨V,m,r⟩ := exists_max_image (choices B D) card ⟨_,p⟩
  obtain ⟨h,a,c⟩ := mem_filter.mp m
  have b := mem_powerset.mp h
  refine ⟨V,deck_good t (t.trans d) b,?_,c,(reserve_lower w).trans ?_⟩
  · rcases eq_or_ssubset_of_subset b with l|l
    · rwa [l]
    obtain ⟨v,q⟩ := sdiff_nonempty.mpr l.2
    obtain ⟨f,e⟩ := mem_sdiff.mp q
    by_contra! i
    have z := (deck_weight_le y f).trans g
    have x : insert v V ∈ choices B D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset f b),a.trans (subset_insert _ _),?_⟩
      rw [sum_insert e]
      linarith
    have o := r _ x
    rw [card_insert_of_notMem e] at o
    omega
  · exact sum_le_sum_of_subset_of_nonneg (reserve_pairs a)
      fun _ l _ => deck_weight_nn y (b (mem_filter.mp l).1)

end
end Erdos1189.Dense.GridMass
