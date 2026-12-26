import Erdos1189.Envelope
/-! The finite list is a real greedy prefix even among all primes
and all positive depths. The first k binary items suffice for this check. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
variable {p t s k n j i : ℕ} {a b d : ℝ}

theorem unit_min {z : Item} (h : z.1.Prime) : 1 ≤ weight z := by
  have t := h.two_le
  have b : 1 ≤ fee z := by unfold fee; omega
  unfold weight
  exact_mod_cast b

theorem packed_card (h : 0 < k) : (selected k).card < k := by
  have w : ∀ i ∈ selected k, 1 ≤ weight i := fun i m =>
    unit_min (mem_tags.mp (in_selected h m).1).1
  have t := lt_of_le_of_lt (sum_le_sum w) (selected_small h)
  simpa using t

theorem binary_missing (h : 0 < k) : ∃ t < k, (2,t) ∉ selected k := by
  by_contra! e
  have inj : Set.InjOn (fun i : ℕ => ((2:ℕ),i)) (↑(range k)) :=
    fun a _ b _ g => congrArg Prod.snd g
  have s : (range k).image (fun i : ℕ => ((2:ℕ),i)) ⊆ selected k := by
    intro z m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact e _ (mem_range.mp u)
  have := card_le_card s
  rw [card_image_of_injOn inj,card_range] at this
  exact (packed_card h).not_ge this

theorem price_floor (h : 0 < k) :
    1 / ((k:ℝ)+1) ≤ price k ∧ ∀ t ≥ k, tauTerm t ≤ price k := by
  obtain ⟨i,u,e⟩ := binary_missing h
  have m : (2,i) ∈ tags k := mem_tags.mpr ⟨Nat.prime_two,h,u⟩
  have v : speed (2,i) ≤ price k := le_of_not_gt fun t => e (comes_first h m t)
  have g : tauTerm i ≤ price k := by simpa [speed,weight,fee,worth] using v
  refine ⟨le_trans ?_ ((tau_lower i).trans g),fun t s => (tau_strict (u.trans_le s)).le.trans g⟩
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : (i:ℝ)+1 ≤ k := by exact_mod_cast u
  linarith

theorem comes_all (h : 0 < k) {z : Item} (m : z.1.Prime) (e : price k < speed z) :
    z ∈ selected k := by
  refine comes_first h (mem_tags.mpr ⟨m,?_,?_⟩) e
  · have u := ((price_floor h).1.trans_lt e)
    have g := (high_strict m (by positivity : 0 < (k:ℝ)+1)).mp u
    have d := g.trans_le (mul_le_of_le_one_right (by positivity) (worth_le _))
    unfold weight at d
    exact Nat.le_of_lt_succ (by exact_mod_cast d : fee z < k+1)
  · by_contra! s
    apply e.not_ge
    refine le_trans ?_ ((price_floor h).2 _ s)
    exact div_le_self (tauTerm_pos _).le (unit_min m)

theorem true_price (h : 0 < k) :
    (∀ z : Item, z.1.Prime → price k < speed z → z ∈ selected k) ∧
    (∀ z ∈ selected k, z.1.Prime ∧ price k ≤ speed z) ∧
      (∑ z ∈ selected k, weight z) < (k:ℝ) ∧
      (k:ℝ) ≤ (∑ z ∈ selected k, weight z) + weight (greedy k (span k)) := by
  refine ⟨fun _ => comes_all h,fun _ m =>
    ⟨(mem_tags.mp (in_selected h m).1).1,(in_selected h m).2⟩,selected_small h,?_⟩
  have g := range_full k
  rw [←succ_span h,step_bill] at g
  rw [selected,total_weight (greedy_injective (span_lt h).le),weight]
  exact_mod_cast g

end
end Erdos1189.Refined
