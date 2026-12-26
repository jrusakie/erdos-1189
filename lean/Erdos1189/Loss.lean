import Erdos1189.Ledger
/-! Waste is all capacity that is empty or below a fixed efficiency benchmark. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real
variable {k n i m r p : ℕ} {u a b d : ℝ}
variable {f : ℕ → ℕ} {H S T : Finset ℕ}

def good (f : ℕ → ℕ) (n : ℕ) (d : ℝ) :=
  useful (range n) (speed ∘ visits f) (1/d)
def units (f : ℕ → ℕ) (S : Finset ℕ) := ∑ i ∈ S, weight (visits f i)
def waste (k : ℕ) (f : ℕ → ℕ) (n : ℕ) (d : ℝ) := (k:ℝ) - units f (good f n d)
def rest (f : ℕ → ℕ) (n : ℕ) (d : ℝ) := range n \ good f n d

theorem good_mem : i ∈ good f n d ↔ i < n ∧ 1/d ≤ speed (visits f i) := by
  simp [good,useful]

theorem good_sub (f : ℕ → ℕ) (n : ℕ) (d : ℝ) : good f n d ⊆ range n := filter_subset _ _

theorem units_nonneg (f : ℕ → ℕ) (S : Finset ℕ) : 0 ≤ units f S :=
  sum_nonneg fun _ _ => weight_nonneg _

theorem units_mono (e : S ⊆ T) (f : ℕ → ℕ) : units f S ≤ units f T :=
  sum_le_sum_of_subset_of_nonneg e fun _ _ _ => weight_nonneg _

theorem Route.units_le (h : Route k f n) (e : S ⊆ range n) : units f S ≤ k :=
  ((units_mono e f).trans_eq (income_weight (visits f) n)).trans (Nat.cast_le.mpr h.2)

theorem Route.waste_nn (h : Route k f n) (d : ℝ) : 0 ≤ waste k f n d :=
  sub_nonneg.mpr (h.units_le (good_sub _ _ _))

theorem Route.rest_le (h : Route k f n) (d : ℝ) : units f (rest f n d) ≤ waste k f n d := by
  rw [waste,le_sub_iff_add_le,rest,units,units,sum_sdiff (good_sub _ _ _)]
  exact h.units_le (Subset.refl _)

theorem Route.high (h : Route k f n) (v : 0 < d) :
    High k d ((good f n d).image (visits f)) := by
  constructor
  · intro z m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact h.box.1 i (good_mem.mp u).1
  · intro z m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact (basket_mem v).mpr ⟨h.1 i (good_mem.mp u).1,(good_mem.mp u).2⟩

theorem Route.few (h : Route k f n) (v : 0 < d) :
    ((good f n d).card : ℝ) ≤ d * log ((k:ℝ)+1) := by
  have t := (h.high v).count v
  rwa [card_image_of_injective _ (visits_inj _)] at t

theorem Route.guests (h : Route k f n) (v : 0 < d) :
    (n:ℝ) ≤ d * log ((k:ℝ)+1) + waste k f n d := by
  have e : ((rest f n d).card:ℝ) ≤ units f (rest f n d) := by
    rw [←mul_one ((rest f n d).card:ℝ),←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun i m => ?_
    have l := (h.1 _ (mem_range.mp (mem_sdiff.mp m).1)).one_lt
    unfold weight
    exact_mod_cast (show 1 ≤ Refined.fee (visits f i) from Nat.sub_pos_of_lt l)
  have w := card_sdiff_add_card_eq_card (good_sub f n d)
  rw [card_range] at w
  have y := congrArg (Nat.cast (R:=ℝ)) w
  rw [Nat.cast_add] at y
  change ((rest f n d).card:ℝ) + (good f n d).card = n at y
  linarith only [y,h.few v,e,h.rest_le d]


theorem Route.toll (h : Route k f n) (v : 0 < d) :
    (k:ℝ)*log d - payout d - waste k f n d*(1+log d) ≤ paidOrder (visits f) n := by
  have g : ∑ i ∈ good f n d, benefit d (visits f i) ≤ payout d := by
    have e := (h.high v).2
    have t := sum_le_sum_of_subset_of_nonneg (f:=benefit d) e (fun _ m _ => benefit_nn v m)
    rwa [sum_image (visits_inj f).injOn] at t
  have x : ∑ i ∈ good f n d, penalty (visits f i) =
      units f (good f n d)*log d - ∑ i ∈ good f n d, benefit d (visits f i) := by
    rw [sum_congr rfl (fun i m => normalize_penalty (z:=visits f i) v
      (h.1 _ (good_mem.mp m).1)),sum_sub_distrib,←sum_mul]
    rfl
  have y : -waste k f n d ≤ ∑ i ∈ rest f n d, penalty (visits f i) := by
    refine (neg_le_neg (h.rest_le d)).trans ?_
    rw [units,←sum_neg_distrib]
    refine sum_le_sum fun i m => penalty_lower (z:=visits f i) ?_
    exact h.1 _ (mem_range.mp (mem_sdiff.mp m).1)
  have o : paidOrder (visits f) n =
      (∑ i ∈ rest f n d, penalty (visits f i)) + ∑ i ∈ good f n d, penalty (visits f i) :=
    (sum_sdiff (good_sub _ _ _)).symm
  rw [o,x]
  unfold waste at *
  linarith only [y,g]

theorem Route.overall (h : Route k f n) (u : 0 < k) (v : 0 < d) :
    ledger k f n ≤ J k - k*log d + payout d + k*(2/log k) +
      waste k f n d*(1+log d) - (price k - 1/d)*(waste k f n d)^2/2 := by
  have l := deficit u h.box (show price k - 1/d ≤ price k from sub_le_self _ (by positivity))
  rw [gap,sub_sub_cancel] at l
  change twice k n (weight ∘ visits f) (worth ∘ visits f) +
    (price k - 1/d)*(waste k f n d)^2 ≤ _ at l
  unfold ledger
  linarith only [h.toll v,l]

end
end Erdos1189.Refined
