import Erdos1189.AllHeaders
/-! Control large alphabets by grouping the occurrences by their read count.
Only the logarithm of the number of possible read counts is lost. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real 
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}

def BandLimit (K : ℝ) := 1 ≤ K ∧ ∀ x : ℝ, 0 < x → ((band x).card:ℝ) * log x ≤ K*x

theorem BandLimit.count (g : BandLimit K) (l : 0 < log k) (v : sqrt k ≤ a) :
    ((band a).card:ℝ) ≤ 2*K*a / log k := by
  have p := (Real.log_pos_iff (Nat.cast_nonneg _)).mp l
  have z : 0 < (k:ℝ) := zero_lt_one.trans p
  have y := log_le_log (sqrt_pos.mpr z) v
  rw [Real.log_sqrt z.le] at y
  have w := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (band a).card)
  rw [le_div_iff₀ l]
  linarith only [w,g.2 _ ((sqrt_pos.mpr z).trans_le v)]

def readingAt (f : ℕ → ℕ) (n C : ℕ) (d : ℝ) (t : ℕ) :=
  (tall f n d C).filter fun i => (visits f i).2 = t

theorem Route.at_level (u : Route k f n) (v : 0 < d)
    (e : i ∈ readingAt f n C d t) :
    (C:ℝ) ≤ d * tauTerm t ∧ f i ∈ band (d*tauTerm t) := by
  obtain ⟨m,l⟩ := mem_filter.mp e
  have q := (tall_mem.mp m).1
  have w := (u.high v).cap v (mem_image_of_mem _ q)
  rw [worth,l] at w
  exact ⟨(tall_weight m).trans w,(mem_band (mul_pos v (tauTerm_pos _)).le).mpr
    ⟨u.1 _ (good_mem.mp q).1,w⟩⟩

theorem Route.level_size (u : Route k f n) (g : BandLimit K) (l : 0 < log k)
    (v : 0 < d) (r : sqrt k ≤ C) (t : ℕ) :
    ((readingAt f n C d t).card:ℝ) ≤ (2*K*d / log k)*tauTerm t := by
  rcases (readingAt f n C d t).eq_empty_or_nonempty with m|m
  · have := tauTerm_pos t
    have := g.1
    rw [m,card_empty,Nat.cast_zero]; positivity
  obtain ⟨i,q⟩ := m
  have e := g.count l (r.trans (u.at_level v q).1)
  rw [show (2*K*d / log k)*tauTerm t = 2*K*(d*tauTerm t) / log k by ring]
  refine le_trans (Nat.cast_le.mpr ?_) e
  apply card_le_card_of_injOn f
  · exact fun _ m => (u.at_level v m).2
  · intro j o i w h
    exact visits_inj f (Prod.ext h ((mem_filter.mp o).2.trans (mem_filter.mp w).2.symm))


def slow (k : ℕ) := 1 + log (log k)
def groupLimit (k C : ℕ) (d K : ℝ) :=
  2*K*C / log k*d + (2*K*d / log k)*slow k*C

theorem slow_ge (l : 1 ≤ log k) : 1 ≤ slow k := le_add_of_nonneg_right (log_nonneg l)
theorem slow_le (l : 1 ≤ log k) : slow k ≤ log k := by
  unfold slow
  linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le l)]

theorem log_log_le (l : 1 ≤ log k) : log (log k + 1) ≤ slow k := by
  have p := zero_lt_one.trans_le l
  have w := log_le_log (by positivity) (show log k+1 ≤ 2*log k by linarith)
  rw [log_mul (by norm_num) p.ne'] at w
  have q := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold slow
  linarith

theorem Route.tall_bound (u : Route k f n) (g : BandLimit K) (l : 1 ≤ log k)
    (v : 0 < d) (r : sqrt k ≤ C) (e : d ≤ C * log k) :
    ((tall f n d C).card:ℝ) ≤ (2*K*d / log k)*slow k := by
  have p := zero_lt_one.trans_le l
  have t : 0 < (C:ℝ) := (sqrt_pos.mpr (zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp p))).trans_le r
  have o : tall f n d C ⊆ (range ⌊log k⌋₊).biUnion (readingAt f n C d) := by
    intro i m
    have q := u.admissible v (tall_mem.mp m).1
    have a := (mul_le_mul_of_nonneg_right (tall_weight m)
      (show 0 ≤ ((visits f i).2:ℝ)+1 by positivity)).trans (q.trans e)
    refine mem_biUnion.mpr ⟨(visits f i).2,mem_range.mpr ?_,mem_filter.mpr ⟨m,rfl⟩⟩
    exact Nat.le_floor (by push_cast; exact le_of_mul_le_mul_left a t)
  have w := (card_le_card o).trans card_biUnion_le
  refine le_trans (Nat.cast_le.mpr w) ?_
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum fun t _ => u.level_size g p v r t) ?_
  rw [←mul_sum,sum_tauTerm_eq_log]
  have z := g.1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (log_le_log (by positivity) (add_le_add (Nat.floor_le p.le) le_rfl)).trans (log_log_le l)

theorem Route.groups (u : Route k f n) (g : BandLimit K) (l : 1 ≤ log k)
    (v : 0 < d) (r : sqrt k ≤ C) (e : d ≤ C * log k) :
    groupCost f n d C ≤ groupLimit k C d K :=
  add_le_add (mul_le_mul_of_nonneg_right (g.count (zero_lt_one.trans_le l) r) v.le)
    (mul_le_mul_of_nonneg_right (u.tall_bound g l v r e) (Nat.cast_nonneg _))

end
end Erdos1189.Refined
