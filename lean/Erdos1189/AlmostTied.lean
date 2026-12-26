import Erdos1189.AddedCost
/-! Count near ties as integers. No prime-counting theorem in short
intervals, or separation assumption on the efficiencies, is required. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real 
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}

def edge (k : ℕ) := basket (benchmark k) \ selected k

theorem interval_count (q : 0 ≤ a) (l : a ≤ b) :
    ((Icc ⌈a⌉₊ ⌊b⌋₊).card:ℝ) ≤ 1 + (b-a) := by
  have t := Nat.le_ceil a
  have u := Nat.floor_le (q.trans l)
  have w : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 := Nat.ceil_le.mpr
    (by push_cast; exact l.trans (Nat.lt_floor_add_one _).le)
  rw [Nat.card_Icc,Nat.cast_sub w,Nat.cast_succ]
  linarith

variable (z : Window K k)
include z

theorem Window.leftover {x : Item} (m : x ∈ edge k) :
    x.1.Prime ∧ speed x ≤ price k ∧ radius k * worth x ≤ weight x ∧
      weight x ≤ benchmark k * worth x := by
  obtain ⟨f,g⟩ := mem_sdiff.mp m
  obtain ⟨p,t⟩ := (basket_mem z.dp).mp f
  have s := le_of_not_gt fun e => g (comes_all z.pos p e)
  refine ⟨p,s,?_,(high_exp p z.dp).mp t⟩
  apply le_of_not_gt
  exact fun q => s.not_gt (by rw [←rev_radius]; exact (high_strict p (radius_pos z.pos)).mpr q)

theorem Window.edge_depth {x : Item} (m : x ∈ edge k) : x.2 ∈ Finset.range k := by
  obtain ⟨p,_,_,f⟩ := z.leftover m
  have t := (le_mul_of_one_le_left (show 0 ≤ (x.2:ℝ)+1 by positivity)
    (unit_min p)).trans ((unit_budget f z.dp.le).trans z.dk)
  exact mem_range.mpr (by exact_mod_cast t : x.2+1 ≤ k)

theorem Window.edge_count (t : ℕ) :
    (((edge k).filter (fun x => x.2 = t)).card:ℝ) ≤ 1 + radius k / log k ^ 3 := by
  have w := tauTerm_pos t
  have y := radius_pos z.pos
  have r := interval_count (mul_nonneg y.le w.le) (mul_le_mul_of_nonneg_right z.next.le w.le)
  refine le_trans (le_trans (Nat.cast_le.mpr ?_) r) ?_
  · apply card_le_card_of_injOn fee
    · intro x u
      obtain ⟨m,e⟩ := mem_filter.mp u
      obtain ⟨_,_,a,b⟩ := z.leftover m
      rw [worth,e] at a b
      exact mem_Icc.mpr ⟨Nat.ceil_le.mpr a,Nat.le_floor b⟩
    · intro x u j l f
      have i := (z.leftover (mem_filter.mp u).1).1.two_le
      have s := (z.leftover (mem_filter.mp l).1).1.two_le
      exact Prod.ext (by unfold fee at f; omega)
        ((mem_filter.mp u).2.trans (mem_filter.mp l).2.symm)
  · have := z.lp
    have q := mul_le_mul_of_nonneg_left (show tauTerm t ≤ 1 from worth_le (2,t))
      (show 0 ≤ radius k / log k ^ 3 by positivity)
    unfold benchmark
    rw [div_eq_mul_inv,mul_one] at q
    rw [one_div, div_eq_mul_inv]
    linarith only [q]

theorem Window.edge_cost :
    ∑ x ∈ edge k, weight x ≤ (1 + radius k / log k ^ 3) * benchmark k * log ((k:ℝ)+1) := by
  have p := z.dp
  rw [←sum_fiberwise_of_maps_to (g:=Prod.snd) (fun _ m => z.edge_depth m),←sum_tauTerm_eq_log,
    mul_sum]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (sum_le_sum (g:=fun _ => benchmark k * tauTerm t) fun x e => ?_) ?_
  · obtain ⟨m,l⟩ := mem_filter.mp e
    simpa [worth,l] using (z.leftover m).2.2.2
  · rw [sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (z.edge_count t) (mul_pos p (tauTerm_pos _)).le


theorem Window.interaction :
    radius k * benchmark k / log k ^ 2 ≤ K^2 * remCost k := by
  have t := z.lp
  have h := z.dp
  have l := z.prime.1
  have u := z.xp
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (z.next.le.trans z.limit) z.limit h.le (by positivity)) (by positivity)) ?_
  rw [←sq,mul_pow,X,Real.sq_sqrt (by positivity),remCost]
  exact le_of_eq (by field_simp)

theorem Window.edge_total :
    ∑ x ∈ edge k, weight x ≤ (2+2*K^2)*remCost k := by
  have t := z.lp
  have y := radius_pos z.pos
  have p := z.dp
  refine z.edge_cost.trans ?_
  have e := mul_le_mul_of_nonneg_left (log_later' z.pos z.l1)
    (show 0 ≤ (1+radius k / log k ^ 3) * benchmark k by positivity)
  have q := z.bench_rem (n:=1) (by decide)
  rw [pow_one] at q
  refine e.trans ?_
  calc _ = 2*(benchmark k*log k) + 2*(radius k*benchmark k / log k ^ 2) := by
          field_simp
       _ ≤ _ := by linarith only [q,z.interaction]

theorem Window.marginal : benchmark k * price k ≤ 2 := by
  have h := radius_pos z.pos
  have q := (div_le_one_of_le₀ (one_le_pow₀ (n:=3) z.l1) (by have := z.lp; positivity))
  rw [benchmark,←rev_radius,mul_right_comm,mul_one_div,div_self h.ne',one_mul]
  linarith only [q]

theorem Window.edge_value {x : Item} (m : x ∈ edge k) :
    benefit (benchmark k) x ≤ 3 * weight x := by
  obtain ⟨p,t,_,_⟩ := z.leftover m
  have q := (mul_le_mul_of_nonneg_left t z.dp.le).trans z.marginal
  have y : log (benchmark k*speed x) ≤ 1 :=
    (log_le_sub_one_of_pos (mul_pos z.dp (speed_pos p))).trans (by linarith only [q])
  unfold benefit
  linarith only [mul_le_mul_of_nonneg_right (bonus_le x.2) (weight_nonneg x),
    mul_le_mul_of_nonneg_left y (weight_nonneg x)]


omit z in
theorem selected_at (h : 0 < k) (v : 0 < d) :
    paidOrder (greedy k) (span k) =
      (bill (greedy k) (span k):ℝ)*log d - ∑ x ∈ selected k, benefit d x := by
  have g : paidOrder (greedy k) (span k) = ∑ x ∈ selected k, penalty x :=
    (sum_image (f:=penalty) (greedy_injective (span_lt h).le)).symm
  rw [g,sum_congr rfl (fun x m => normalize_penalty (z:=x) v
    (mem_tags.mp (in_selected h m).1).1),sum_sub_distrib,←sum_mul,selected,
    total_weight (greedy_injective (span_lt h).le)]

theorem Window.close : payout (benchmark k) - k*log (benchmark k) ≤
    -paidOrder (greedy k) (span k) + 3 * ((2+2*K^2)*remCost k) := by
  have l := (greedy_high z.pos).2.trans (basket_mono (radius_pos z.pos) z.next.le)
  have f : ∑ x ∈ edge k, benefit (benchmark k) x ≤ 3 * ((2+2*K^2)*remCost k) := by
    refine le_trans (sum_le_sum fun _ m => z.edge_value m) ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left z.edge_total (by norm_num)
  have e : payout (benchmark k) = (∑ x ∈ edge k, benefit (benchmark k) x) +
      (∑ x ∈ selected k, benefit (benchmark k) x) := (sum_sdiff l).symm
  have u := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (span_small z.pos).le : (bill (greedy k) (span k):ℝ) ≤ k)
    (log_nonneg ((radius_one z.pos).trans z.next.le))
  rw [e,selected_at z.pos z.dp]
  linarith only [f,u]

theorem Window.fast : Fast k := by
  refine ⟨z.pos,z.l1,?_⟩
  have u : 7 * remCost k ≤ k := by
    rw [remCost,←mul_div_assoc,div_le_iff₀ z.lp,mul_comm (7:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [z.long]) (Nat.cast_nonneg _)
  have v := z.radius_rem (n:=1) (by decide)
  rw [pow_one] at v
  have t := mul_le_mul_of_nonneg_left (log_later' z.pos z.l1) (radius_pos z.pos).le
  linarith only [u,v,t,le_mul_of_one_le_right (radius_pos z.pos).le z.l1]

end
end Erdos1189.Refined
