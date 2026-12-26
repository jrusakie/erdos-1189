import Erdos1189.FdWalk

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

/-! Amortize over *distinct* stock sizes, including all failed heights. -/

theorem debit_loop (t : FixedTest f) (l : 5 ≤ k) (v : m ∈ largestModulus k)
    (a : Multiset Mask →+ ℕ) (g : ℕ → ℕ) (mg : Monotone g)
    (pay : ∀ U ⊆ Hull.stockAt m, k ≤ U.card → Icc 2 b ⊆ U →
      ∀ i < U.card, g i + a (rootTree f k U).2 ≤ g U.card)
    (d : 12+b*(b+1) ≤ k) (s : x ≤ m) :
    g (Hull.stockAt (x-1)).card + a (loop f k n x).2 ≤ g (Hull.stockAt m).card := by
  induction n generalizing x with
  | zero =>
    simp only [loop,map_zero,add_zero]
    exact mg (card_le_card (pool_mono ((Nat.sub_le x 1).trans s)))
  | succ n ih =>
    have u := pool_mono s
    have bill : g (Hull.stockAt (x-1)).card + a (attempt f k x).2 ≤ g (Hull.stockAt x).card := by
      simp only [attempt]
      split
      next h =>
        have r := h.1.trans (low_card (A:=Hull.stockAt x) (filter_subset _ _))
        exact pay _ u h.1 (small_in_pool (d.trans r)) _ h.2
      · rw [map_zero,add_zero]
        exact mg (card_le_card (pool_mono (Nat.sub_le x 1)))
    rw [loop]
    dsimp only
    split
    next z =>
      have lt : x < m := s.lt_of_ne (by rintro rfl; exact done_at t l v z)
      have z' := ih (x:=x+1) lt
      rw [Nat.add_sub_cancel] at z'
      dsimp only
      rw [map_add,←add_assoc]
      exact (Nat.add_le_add_right bill _).trans z'
    · exact bill.trans (mg (card_le_card u))

def finalStock (k : ℕ) := Hull.stockAt (erdos_1189.parts.ii.answer k).1

theorem debit_run (l : 5 ≤ k) (a : Multiset Mask →+ ℕ) (g : ℕ → ℕ) (mg : Monotone g)
    (d : 12+b*(b+1) ≤ k)
    (pay : ∀ U ⊆ finalStock k, k ≤ U.card → Icc 2 b ⊆ U →
      ∀ i < U.card, g i + a (rootTree scan k U).2 ≤ g U.card) :
    a (fixedRun k).2 ≤ g (stock k) := by
  rw [fixedRun,ite_eq_left l]
  have v := (Dense.answer_least l).1
  exact le_trans (Nat.le_add_left _ _)
    (debit_loop scan_ok l v a g mg pay d (le_trans (by omega : 1 ≤ k+1) (size_lower v)))

theorem fixed_bill (p : Short q b) (e : b ≤ cutoff k) (l : 5 ≤ k)
    (d : 12+b*(b+1) ≤ k) (t : 3*stock k ≤ 4*k) :
    (fixedRun k).2.card ≤ fund k q b (stock k) := by
  apply debit_run l Multiset.cardHom (fund k q b) (fun _ _ h => fund_mono _ _ _ h) d
  intro U s h r i v
  have c : U.card ≤ stock k := card_le_card s
  exact (Nat.add_le_add_left (cost_root p e scan_ok l (fun j m => Hull.valid _ _ (s m)) h) _).trans
    (fund_step (by omega) h (by omega) v r)

theorem unusual_bill (p : Short q b) (e : b ≤ cutoff k) (l : 5 ≤ k)
    (d : 12+b*(b+1) ≤ k) (t : 3*stock k ≤ 4*k) :
    unusual q b (fixedRun k).2 ≤ stock k * Fc.fee k (stock k) := by
  apply debit_run l (unusual q b) (fun n => n * Fc.fee k (stock k))
    (fun _ _ h => Nat.mul_le_mul_right _ h) d
  intro U s h _ i v
  have c : U.card ≤ stock k := card_le_card s
  have u := unusual_root p e scan_ok l (fun j m => Hull.valid _ _ (s m)) h (by omega)
  refine (Nat.add_le_add_left (u.trans (Fc.fee_mono k c)) _).trans ?_
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ v

theorem fixed_saving (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L*(fixedRun k).2.card < (stock k-q).choose k := by
  obtain ⟨b,_,h⟩ := short_exists (q+1)
  filter_upwards [fund_small q b L,small_deficit 3,eventually_ge_atTop 5,
    eventually_ge_atTop (12+b*(b+1)),eventually_ge_atTop (2^b)] with k y r l d p
  have e : b ≤ cutoff k := Nat.le_log_of_pow_le (by decide : 1 < 2) p
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (fixed_bill h e l d (by omega))) y

theorem fixed_actual (q L C : ℕ) : ∀ᶠ k : ℕ in atTop,
    L*(fixedRun k).2.card < ((used k C (erdos_1189.parts.ii.answer k).1).ncard-q).choose k := by
  filter_upwards [exact_stock C,fixed_saving q L] with k s b
  rw [s _ le_rfl, Set.ncard_coe_finset]
  exact b

theorem fixed_scaled (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      k^q * (L*(fixedRun k).2.card) < (stock k-k)^q * (stock k).choose k := by
  obtain ⟨_,u⟩ := bound_shift q
  filter_upwards [u,fixed_saving q L,eventually_gt_atTop 0] with k a b h
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b (by positivity)) (shifted_scale q a.1)

end
end Erdos1189.Fixed
