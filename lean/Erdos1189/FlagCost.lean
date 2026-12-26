import Erdos1189.Tally
/-! Sum the bound for tails over all efficient steps. Repeated primes
are allowed, but each dangerous position costs at most once. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

def dangerous (L : List (Place N)) (A : Finset ℕ) (h : ℕ) :=
  (range L.length).filter fun i => ∃ v : i < L.length, L[i] ∈ beacons L A h

theorem dangerous_mem (v : i < L.length) :
    i ∈ dangerous L A h ↔ L[i] ∈ beacons L A h :=
  ⟨fun m => let ⟨_,u⟩ := (mem_filter.mp m).2; u,
   fun m => mem_filter.mpr ⟨mem_range.mpr v,v,m⟩⟩

def flagCap (k h : ℕ) := 2*(k:ℝ) / (h+1)

variable (R : Reading k r B C h A L P Q Y)
include R

theorem Reading.beacons_bound : ((beacons L A h).card:ℝ) ≤ flagCap k h := by
  rw [flagCap,le_div_iff₀ (by positivity)]
  exact_mod_cast R.density

theorem Reading.marked_bound : ((marked L A h).card:ℝ) ≤ flagCap k h :=
  (Nat.cast_le.mpr card_image_le).trans R.beacons_bound

theorem Reading.dangerous_bound : ((dangerous L A h).card:ℝ) ≤ flagCap k h := by
  refine le_trans (Nat.cast_le.mpr ?_) R.beacons_bound

  have v (i : ↥(dangerous L A h)) : i.val < L.length := mem_range.mp (mem_filter.mp i.property).1
  let f (i : ↥(dangerous L A h)) : ↥(beacons L A h) :=
    ⟨L[i.val]'(v i),(dangerous_mem (v i)).mp i.property⟩
  apply card_le_card_of_injective (f:=f)
  intro x y g
  exact Subtype.ext (R.steps.1.getElem_inj_iff.mp (congrArg Subtype.val g))

theorem Reading.rough_sum {S : Finset ℕ} (u : S ⊆ good (columns L) L.length d)
    (v : 0 < d) :
    tally S (rough L (marked L A h) Y) ≤ d * log ((k:ℝ)+1) * B + flagCap k h * C := by
  let D := dangerous L A h
  have t := (Nat.cast_le.mpr (card_le_card u)).trans (R.route.few v)
  have g : ((S.filter fun i => i ∈ D).card:ℝ) ≤ flagCap k h :=
    (Nat.cast_le.mpr (card_le_card (fun _ m => (mem_filter.mp m).2))).trans R.dangerous_bound
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg _)))
  rw [←nsmul_eq_mul,←nsmul_eq_mul,←sum_const,←sum_const,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun i m => ?_
  have l := (good_mem.mp (u m)).1
  split
  next => exact (Nat.cast_le.mpr (R.rough_lt l _).le).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  next j =>
    rw [add_zero]
    exact Nat.cast_le.mpr (R.rough_light l (fun t => j ((dangerous_mem l).mpr t))).le

end
end Erdos1189.Refined
