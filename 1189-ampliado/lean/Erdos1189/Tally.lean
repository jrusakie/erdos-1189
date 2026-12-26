import Erdos1189.Debits
/-! Partition the charges by efficiency and then by alphabet size. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real
variable {k n i m r p : ℕ} {u a b d : ℝ}
variable {f : ℕ → ℕ} {H S T : Finset ℕ}

open Incidence

def lowSet (f : ℕ → ℕ) (n : ℕ) (d : ℝ) (p : ℕ) :=
  (good f n d).filter fun i => f i ≤ p
def tall (f : ℕ → ℕ) (n : ℕ) (d : ℝ) (p : ℕ) :=
  (good f n d).filter fun i => ¬f i ≤ p

def tally (S : Finset ℕ) (Y : ℕ → Finset ℕ) := ∑ i ∈ S, ((Y i).card:ℝ)

theorem tally_le {Y : ℕ → Finset ℕ} (e : S ⊆ range n)
    (t : ∀ i < n, (Y i).card ≤ fee (visits f i)) :
    tally S Y ≤ units f S :=
  sum_le_sum fun _ m => Nat.cast_le.mpr (t _ (mem_range.mp (e m)))

theorem tally_total (Y : ℕ → Finset ℕ) (n : ℕ) :
    tally (range n) Y = (total Y n:ℝ) := by simp [tally,total]

theorem tally_part {Y Z : ℕ → Finset ℕ} (e : S ⊆ range n) (t : ∀ i ∈ S, (Y i).card ≤ (Z i).card) :
    tally S Y ≤ (total Z n:ℝ) :=
  (sum_le_sum (s:=S) (f:=fun i => ((Y i).card:ℝ)) (g:=fun i => ((Z i).card:ℝ))
    (fun _ m => Nat.cast_le.mpr (t _ m))).trans
      ((sum_le_sum_of_subset_of_nonneg e fun _ _ _ => Nat.cast_nonneg _).trans_eq (tally_total Z n))

theorem tall_mem : i ∈ tall f n d p ↔ i ∈ good f n d ∧ p < f i := by
  simp [tall]

theorem tall_sub (f : ℕ → ℕ) (n : ℕ) (d : ℝ) (p : ℕ) : tall f n d p ⊆ range n :=
  (filter_subset _ _).trans (good_sub _ _ _)

theorem Route.tally_split (h : Route k f n) (d : ℝ) (p : ℕ) {Y : ℕ → Finset ℕ}
    (t : ∀ i < n, (Y i).card ≤ Refined.fee (visits f i)) :
    (total Y n:ℝ) ≤ waste k f n d + units f (lowSet f n d p) + tally (tall f n d p) Y := by
  have e : tally (rest f n d) Y + (tally (lowSet f n d p) Y + tally (tall f n d p) Y) =
      (total Y n:ℝ) := by
    rw [←tally_total,rest,tally,tally,tally,tally,lowSet,tall,sum_filter_add_sum_filter_not,
      sum_sdiff (good_sub _ _ _)]
  rw [←e,←add_assoc]
  exact add_le_add (add_le_add ((tally_le sdiff_subset t).trans (h.rest_le d))
    (tally_le ((filter_subset _ _).trans (good_sub _ _ _)) t)) le_rfl

theorem Route.admissible (h : Route k f n) (v : 0 < d) (m : i ∈ good f n d) :
    weight (visits f i) * (((visits f i).2:ℝ)+1) ≤ d :=
  unit_budget ((h.high v).cap v (mem_image_of_mem _ m)) v.le

theorem Route.one_base (h : Route k f n) (v : 0 < d) (q : p.Prime)
    (s : S ⊆ good f n d) (e : ∀ i ∈ S, f i = p) : units f S ≤ d := by
  have w : 0 < width p := width_pos q
  have z : S.card ≤ ⌊d / width p⌋₊ := by
    refine le_trans ?_ (card_range _).le
    apply card_le_card_of_injOn (fun i => (visits f i).2)
    · intro i m
      have u := h.admissible v (s m)
      have t : weight (visits f i) = width p := congrArg width (e i m)
      rw [t] at u
      apply mem_range.mpr
      exact Nat.le_floor (by push_cast; exact (le_div_iff₀' w).mpr u)
    · intro i m j l t
      exact visits_inj f (Prod.ext ((e i m).trans (e j l).symm) t)
  have t := (Nat.cast_le.mpr z).trans (Nat.floor_le (by positivity : 0 ≤ d / width p))
  rw [units,sum_congr rfl (fun i m =>
    show weight (visits f i) = width p from congrArg width (e i m)),sum_const,nsmul_eq_mul]
  exact (le_div_iff₀ w).mp t

theorem Route.low_units (h : Route k f n) (v : 0 < d) (p : ℕ) :
    units f (lowSet f n d p) ≤ ((band p).card:ℝ) * d := by
  have g : ∀ i ∈ lowSet f n d p, f i ∈ band p := by
    intro i m
    obtain ⟨l,e⟩ := mem_filter.mp m
    exact (mem_band (Nat.cast_nonneg _)).mpr ⟨h.1 _ (good_mem.mp l).1,
      Nat.cast_le.mpr ((Nat.sub_le _ _).trans e)⟩
  rw [units,←sum_fiberwise_of_maps_to g,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun q m => h.one_base v ((mem_band (Nat.cast_nonneg _)).mp m).1
    ((filter_subset _ _).trans (filter_subset _ _)) (fun _ z => (mem_filter.mp z).2)

end
end Erdos1189.Refined
