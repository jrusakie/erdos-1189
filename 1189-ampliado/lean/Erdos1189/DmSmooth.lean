import Erdos1189.DmRoot

/-! The density of integers with no prime factor exceeding the square root.
Two distinct primes in the complementary interval cannot divide the same row. -/
namespace Erdos1189.Dense
open Finset Filter Real Topology
open scoped Classical
noncomputable section

def multiples (x p : ℕ) := (Icc 1 x).filter (p ∣ ·)
def smooth (x : ℕ) :=
  (Icc 1 x).filter (fun a => ∀ p : ℕ, Nat.Prime p → p ∣ a → p^2 ≤ x)

variable {a p x : ℕ}

theorem mem_multiples : a ∈ multiples x p ↔ (1 ≤ a ∧ a ≤ x) ∧ p ∣ a := by
  rw [multiples,mem_filter,mem_Icc]

theorem multiples_size (x p : ℕ) : (multiples x p).card = x / p := by
  rw [← Nat.card_multiples']
  congr 1
  ext a
  rw [mem_multiples,mem_filter,mem_range]
  omega

theorem multiples_le (x p : ℕ) : ((multiples x p).card:ℝ) ≤ x * (p:ℝ)⁻¹ := by
  rw [multiples_size,←div_eq_mul_inv]
  exact Nat.cast_div_le

theorem multiples_ge (x : ℕ) (u : 0 < p) :
    (x:ℝ) * (p:ℝ)⁻¹ - 1 ≤ ((multiples x p).card:ℝ) := by
  have t := Nat.mod_add_div x p
  have z : x ≤ (x / p + 1) * p := by
    rw [add_mul,one_mul,mul_comm (x / p)]
    have b := Nat.mod_lt x u
    omega
  rw [multiples_size,←div_eq_mul_inv,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  exact_mod_cast z

theorem mem_over : p ∈ over x ↔ (x.sqrt < p ∧ p ≤ x) ∧ p.Prime := by
  rw [over,slice,mem_filter,mem_Ioc]

theorem nonsmooth_eq (x : ℕ) : Icc 1 x \ smooth x = (over x).biUnion (multiples x) := by
  ext a
  rw [Finset.mem_sdiff,smooth,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨m,u⟩
    have e : ¬ ∀ p : ℕ, Nat.Prime p → p ∣ a → p^2 ≤ x := fun v => u ⟨m,v⟩
    push Not at e
    obtain ⟨p,h,t,b⟩ := e
    obtain ⟨g,f⟩ := mem_Icc.mp m
    exact ⟨p,mem_over.mpr ⟨⟨Nat.sqrt_lt'.mpr b,(Nat.le_of_dvd g t).trans f⟩,h⟩,
      mem_multiples.mpr ⟨⟨g,f⟩,t⟩⟩
  · rintro ⟨p,h,u⟩
    obtain ⟨m,e⟩ := mem_multiples.mp u
    obtain ⟨⟨l,_⟩,q⟩ := mem_over.mp h
    exact ⟨mem_Icc.mpr m,fun t => (Nat.sqrt_lt'.mp l).not_ge (t.2 p q e)⟩

theorem smooth_count (x : ℕ) :
    (x:ℝ) - (smooth x).card = ∑ p ∈ over x, ((multiples x p).card:ℝ) := by
  have d : (↑(over x) : Set ℕ).PairwiseDisjoint (multiples x) := by
    intro p h q t ne
    obtain ⟨⟨u,_⟩,g⟩ := mem_over.mp h
    obtain ⟨⟨v,_⟩,f⟩ := mem_over.mp t
    refine disjoint_left.mpr fun a i j => ?_
    obtain ⟨⟨r,s⟩,e⟩ := mem_multiples.mp i
    have m := ((Nat.coprime_primes g f).mpr ne).mul_dvd_of_dvd_of_dvd e (mem_multiples.mp j).2
    have z := (Nat.le_of_dvd r m).trans s
    exact (Nat.lt_succ_sqrt' x).not_ge ((show (x.sqrt + 1)^2 ≤ p*q from
      by rw [sq]; exact Nat.mul_le_mul u v).trans z)
  have f : smooth x ⊆ Icc 1 x := filter_subset _ _
  have s := card_sdiff_add_card_eq_card f
  rw [nonsmooth_eq,card_biUnion d,Nat.card_Icc,Nat.add_sub_cancel] at s
  rw [sub_eq_iff_eq_add,←Nat.cast_sum,←Nat.cast_add,s]

theorem smooth_limit :
    Tendsto (fun x : ℕ => (((Finset.Icc 1 x).filter
      (fun a => ∀ p : ℕ, Nat.Prime p → p ∣ a → p^2 ≤ x)).card:ℝ) / x)
      atTop (𝓝 (1 - Real.log 2)) := by
  have p := over_mass.const_sub 1
  have v := p.add (slice_card_limit root_top (eventually_gt_atTop 0))
  rw [add_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' p v ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x u
    change 1 - sliceSum x.sqrt x ≤ ((smooth x).card:ℝ) / x
    rw [le_div_iff₀ (by positivity),sub_mul,one_mul,mul_comm,sub_le_comm,smooth_count,
      sliceSum,mul_sum]
    exact sum_le_sum fun p _ => multiples_le x p
  · filter_upwards [eventually_gt_atTop 0] with x u
    have z := sum_le_sum (s:=over x) (fun p m => multiples_ge x (mem_over.mp m).2.pos)
    rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,←smooth_count] at z
    change ((smooth x).card:ℝ) / x ≤ 1 - sliceSum x.sqrt x + ((over x).card:ℝ) / x
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    change (x:ℝ) * sliceSum x.sqrt x - _ ≤ _ at z
    linarith only [z]

end
end Erdos1189.Dense
