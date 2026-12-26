import Erdos1189.LuMasks
import Erdos1189.LuPrice
import Erdos1189.LzAnswer

/-! All complements of recorded hits, plus a larger class for which
the only certificate of exclusion must meet every possible winner. -/
namespace Erdos1189.Sieved.Meter.Census
open Finset Filter Real Grid Fixed
open scoped Classical
noncomputable section

theorem saving (B q m : ℕ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ L : ℕ, ∀ᶠ k : ℕ in atTop,
      log k ^ B * ((L * (includeAll k b).card:ℕ):ℝ) <
        (live (finalStock k) (k+q) m).card := by
  obtain ⟨b,t,u⟩ := shadow_live B q m
  refine ⟨b,t,fun L => ?_⟩
  filter_upwards [u (2*L),failed_live B q m (2*L),eventually_ge_atTop 5,
    final_range] with k a f l v
  have p := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left L (count (b:=b) l v))) (pow_nonneg p B))
  rw [Nat.mul_add,Nat.cast_add,mul_add]
  rw [Nat.mul_assoc,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm _ (2:ℝ)] at a f
  linarith only [a,f]

theorem reads {D : Mask} {k b : ℕ} (h : D ∈ calls k)
    (ds : List ℕ) (u : ∀ i ∈ ds, i ∈ D) (nd : ds.Nodup)
    (z : ℕ) (a : Grid.Choice) (F : Ga.Flags) :
    let H := Point.seen z a ds
    Ga.seek z a F ds = Point.recover H F ∧
      (D \ H ∈ layers (finalStock k) k → D \ H ∈ includeAll k b) :=
  ⟨Point.seek_eq nd z a F,fun m =>
    mem_union_right _ (mem_filter.mpr ⟨m,D,h,ds,u,z,a,rfl⟩)⟩

end
end Erdos1189.Sieved.Meter.Census
