import Erdos1189.FdUniform

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

variable {i j L : ℕ}

/-! Cost at the level of mark trials, including empty center indices.
Multiplying by any fixed exponential still saves a fixed positive
power of (log k)^k against factorial. -/

def load (k : ℕ) (D : Mask) :=
  (centerKeys k D).card * (errors k D).card + (tracedScan k D).visits.card
def effort (k : ℕ) := ((fixedRun k).2.map (load k)).sum

theorem total_load {S : Multiset Mask} {v B : ℕ}
    (h : ∀ D ∈ S, load k D * v ≤ B) :
    (S.map (load k)).sum * v ≤ S.card * B := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons D S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, add_mul, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (ih (fun _ m => h _ (Multiset.mem_cons_of_mem m)))
      (h _ (Multiset.mem_cons_self _ _))

theorem effort_bound :
    ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*4+1) ≤ width k → effort k * y^(k/16) ≤ B^k * k.factorial := by
  obtain ⟨c,hc⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨2^2 * (2^95 * 4 * c),?_⟩
  filter_upwards [final_range, fixed_saving 0 1, small_deficit 1,eventually_ge_atTop 5]
    with k s g v l
  simp only [one_mul, Nat.sub_zero] at g
  have b : (fixedRun k).2.card ≤ (2^2)^k := by
    rw [←pow_mul]
    exact (g.le.trans (Nat.choose_le_two_pow ..)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  intro y u p w
  rw [←pow_succ'] at w
  rw [mul_pow,mul_assoc]
  refine (total_load ?_).trans (Nat.mul_le_mul_right _ b)
  intro D h
  obtain ⟨z,e,_⟩ := fixed_inside l h
  rw [load,tracedScan_card]
  exact visits_with_indices hc.le l u p w (z.trans s) e

theorem visit_saving :
    ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop,
      (effort k * D^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b := by
  obtain ⟨B,h⟩ := effort_bound
  obtain ⟨n,g⟩ := eventually_atTop.1 h
  let value := fun k => if n ≤ k then effort k else 0
  have test : ∃ B C : ℕ, ∀ k : ℕ, 5 ≤ k → ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*C+1) ≤ width k → value k * y^(k/16) ≤ B^k * k.factorial := by
    refine ⟨B,4,fun k _ y u l w => ?_⟩
    unfold value
    split
    next t => exact g k t y u l w
    · simp
  obtain ⟨b,p,a⟩ := Grid.Stream.log_saving value test
  refine ⟨b,p,fun D => ?_⟩
  filter_upwards [a D,eventually_ge_atTop n] with k z r
  simpa only [value,ite_eq_left r] using z

end
end Erdos1189.Fixed
