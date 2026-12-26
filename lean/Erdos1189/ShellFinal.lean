import Erdos1189.ShellCached

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}


/-! Compare with individual k-sets of the final individually attainable pool,
even after removal of arbitrarily many fixed labels. -/

def stock (k : ℕ) := (Hull.stockAt (erdos_1189.parts.ii.answer k).1).card

theorem small_deficit (L : ℕ) : ∀ᶠ k : ℕ in atTop, L*(stock k-k) < k := by
  have t := missing_limit.const_mul (L:ℝ)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with k a b
  let m := (erdos_1189.parts.ii.answer k).1
  change (L:ℝ) * (((smooth m).card-k : ℕ) / (k:ℝ)) < 1 at a
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at a
  have r : L*((smooth m).card-k) < k := by exact_mod_cast a
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (card_le_card (pooling (le_refl m))) k)) r

theorem bound_shift (q : ℕ) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, k+q ≤ stock k ∧ (run k).2 ≤ C * (stock k-q).choose k := by
  obtain ⟨b,_,h⟩ := short_exists q
  refine ⟨2^b * (q+5),?_⟩
  filter_upwards [eventually_ge_atTop 5,eventually_gt_atTop b,eventually_ge_atTop ((12+b*(b+1))),
    small_deficit 2] with k a c f d
  have l := (answer_least a).1
  have r := pools_grow h c f l
  have t : 2*stock k ≤ 3*k := by omega
  refine ⟨r,?_⟩
  rw [run_eq,expense,ite_eq_left a]
  have u := amortized (x:=1) (n:=3*2^(k-3)) h c.le (by omega) f l
    ((by omega : 1 ≤ k+1).trans (size_lower l)) t
  exact (le_trans (Nat.le_add_left _ _) u).trans (bank_le (by omega) r)

theorem shift_step {s C L y : ℕ} (a : s ≤ C * (y-1).choose k)
    (b : k+1 ≤ y) (d : L*C*(y-k) < k) : L*s < y.choose k := by
  have e : (y-1).choose k * y = y.choose k * (y-k) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ y)] using Nat.choose_mul_succ_eq (y-1) k
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le y)
  calc
    _ ≤ L*(C*(y-1).choose k)*y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = L*C*((y-1).choose k*y) := by ring
    _ = y.choose k*(L*C*(y-k)) := by rw [e]; ring
    _ < y.choose k*y := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

theorem beats_subsets (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L*(run k).2 < (stock k-q).choose k := by
  obtain ⟨C,c⟩ := bound_shift (q+1)
  filter_upwards [c,small_deficit (L*C)] with k a d
  obtain ⟨v,u⟩ := a
  rw [←Nat.sub_sub] at u
  exact shift_step u (by omega) (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (by omega : stock k-q-k ≤ stock k-k)) d)

theorem shifted_scale (q : ℕ) (h : k+q ≤ n) :
    k^q * (n-q).choose k ≤ (n-k)^q * n.choose k := by
  induction q with
  | zero => simp
  | succ q ih =>
    have t : 0 < n-q := by omega
    have e : (n-(q+1)).choose k * (n-q) = (n-q).choose k * (n-q-k) := by
      rw [←Nat.sub_sub]
      simpa only [Nat.sub_add_cancel t] using Nat.choose_mul_succ_eq (n-q-1) k
    calc
      _ = k^q * ((n-(q+1)).choose k * k) := by rw [pow_succ]; ring
      _ ≤ k^q * ((n-(q+1)).choose k * (n-q)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (k^q*(n-q).choose k) * (n-q-k) := by rw [e,mul_assoc]
      _ ≤ ((n-k)^q*n.choose k) * (n-k) := Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = _ := by rw [pow_succ]; ring

theorem beats_scaled (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      k^q * (L*(run k).2) < (stock k-k)^q * (stock k).choose k := by
  obtain ⟨_,u⟩ := bound_shift q
  filter_upwards [u,beats_subsets q L,eventually_gt_atTop 0] with k a b h
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b (by positivity)) (shifted_scale q a.1)

end
end Erdos1189.Shell
