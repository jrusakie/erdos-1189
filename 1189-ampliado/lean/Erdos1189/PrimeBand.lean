import Erdos1189.Annuli
import Erdos1189.BinaryFloor
import Erdos1189.WLower
/-! Prime costs up to a real cutoff. The endpoint p-1 is always
interpreted literally, including p=2 and p=3. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def band (a : ℝ) := primesLE ⌊a+1⌋₊

def width (p : ℕ) := ((p-1:ℕ) : ℝ)

def H (a : ℝ) := ∑ p ∈ band a, width p

def ratio (a : ℝ) (k : ℕ) := H (a * X k) / k

def frequency (a : ℝ) (k : ℕ) := ((band (a * X k)).card : ℝ) / Y k

theorem mem_band (v : 0 ≤ a) : p ∈ band a ↔ p.Prime ∧ width p ≤ a := by
  rw [band,primesLE,mem_filter,mem_Iic,Nat.le_floor_iff (by positivity)]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨h,?_⟩
    rw [width,Nat.cast_sub h.one_lt.le,Nat.cast_one]
    linarith
  · rintro ⟨h,l⟩
    rw [width,Nat.cast_sub h.one_lt.le,Nat.cast_one] at l
    exact ⟨by linarith,h⟩

theorem band_mono (h : a ≤ b) : band a ⊆ band b :=
  filter_subset_filter _ (Iic_subset_Iic.mpr (Nat.floor_mono (by linarith)))

theorem width_pos {p : ℕ} (h : p.Prime) : 0 < width p :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt h.one_lt)

theorem H_nonneg (a : ℝ) : 0 ≤ H a := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem H_le (v : 0 ≤ a) : H a ≤ a * (band a).card := by
  calc
    _ ≤ ∑ _ ∈ band a, a := sum_le_sum fun _ m => ((mem_band v).mp m).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem band_compare (v : 0 ≤ a) :
    (Count1189.primes a).card ≤ (band a).card ∧
    (band a).card ≤ (Count1189.primes a).card + 5 := by
  have t : Count1189.primes a ⊆ band a := by
    intro p m
    obtain ⟨h,g,_⟩ := (Count1189.mem_primes v).mp m
    apply (mem_band v).mpr
    exact ⟨g,(show width p ≤ p by unfold width; exact_mod_cast Nat.sub_le p 1).trans h⟩
  have r : band a ⊆ Count1189.primes a ∪ insert (⌊a+1⌋₊) (range 4) := by
    intro p m
    obtain ⟨h,l⟩ := (mem_band v).mp m
    by_cases q : p < 4
    · exact mem_union_right _ (mem_insert_of_mem (mem_range.mpr q))
    by_cases b : (p:ℝ) ≤ a
    · exact mem_union_left _ ((Count1189.mem_primes v).mpr ⟨b,h,by omega⟩)
    rw [width,Nat.cast_sub h.one_lt.le,Nat.cast_one] at l
    have e : p = ⌊a+1⌋₊ :=
      (Nat.le_floor (by linarith)).antisymm (Nat.lt_succ_iff.mp
        (Nat.floor_lt (by positivity) |>.mpr (by push_cast; linarith)))
    exact mem_union_right _ (mem_insert.mpr (.inl e))
  refine ⟨card_le_card t,(card_le_card r).trans ((card_union_le _ _).trans ?_)⟩
  exact Nat.add_le_add_left ((card_insert_le _ _).trans (by simp)) _

theorem pi_limit (v : 0 ≤ a) : Tendsto (frequency a) atTop (𝓝 (2*a)) := by
  have g := Count1189.pi_scale Count1189.primeLimit v
  have j := g.add (Count1189.invY.const_mul 5)
  rw [mul_zero,add_zero] at j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g j ?_ ?_
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k l
    obtain ⟨r,t,_⟩ := scales l
    have b := (band_compare (mul_nonneg v r.le)).1
    exact div_le_div_of_nonneg_right (by exact_mod_cast b) t.le
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k l
    obtain ⟨r,t,_⟩ := scales l
    have b := (band_compare (mul_nonneg v r.le)).2
    change frequency a k ≤ _ / Y k + 5 * (Y k)⁻¹
    rw [←div_eq_mul_inv,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast b) t.le

end
end Erdos1189.Refined
