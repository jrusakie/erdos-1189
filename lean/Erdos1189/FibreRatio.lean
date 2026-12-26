import Erdos1189.FibreLoss
/-! Multiplicative lower bound for the fraction of surviving words. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable [Fintype J] {a : I → J → ℕ} {i : I} {x : J → ℕ}

def risk (D : J → Finset ℕ) (H : Finset J) : ℝ :=
  (4/3 : ℝ)^H.card / ∏ t ∈ H, ((D t).card : ℝ)

omit [Fintype J] in
theorem risk_nn (D : J → Finset ℕ) (H : Finset J) : 0 ≤ risk D H := by
  unfold risk
  positivity

theorem loss_sum (v : ∀ t, (D t).Nonempty)
    (u : ∑ i ∈ uses S A j, risk D (S i) ≤ 1/4)
    (step : ∀ W ⊆ T.erase j, ((safe D S A a W).card : ℝ) ≤
      (safe D S A a (T.erase j)).card * (4/3 : ℝ)^((T.erase j).card - W.card)) :
    ((safe D S A a (T.erase j)).card : ℝ) ≤ (safe D S A a T).card * (4/3 : ℝ) := by
  let z : ℝ := (safe D S A a (T.erase j)).card
  have n : 0 ≤ z := Nat.cast_nonneg _
  have x : ∀ i ∈ risks S A T j, ((loss D S A a T j i).card : ℝ) ≤ z * risk D (S i) := by
    intro i m
    obtain ⟨p,h⟩ := mem_filter.mp m
    have r := (mem_filter.mp p).2
    have g : T \ S i ⊆ T.erase j := fun t l =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp l).2 (e.symm ▸ r),(mem_sdiff.mp l).1⟩
    have b : (T.erase j).card - (T \ S i).card ≤ (S i).card := by
      have := card_le_card (erase_subset j T)
      have := card_sdiff_add_card_eq_card h
      omega
    have d := step _ g
    have o : 0 < ∏ t ∈ S i, ((D t).card : ℝ) :=
      prod_pos fun t _ => by exact_mod_cast card_pos.mpr (v t)
    rw [risk,←mul_div_assoc,le_div_iff₀ o]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) b) n)
    apply le_trans _ d
    exact_mod_cast loss_factor D S A a T r
  have b : ∑ i ∈ risks S A T j, ((loss D S A a T j i).card : ℝ) ≤ z * (1/4) := by
    apply (sum_le_sum x).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => risk_nn _ _)).trans u) n
  have y : z ≤ ((safe D S A a T).card : ℝ) +
      ∑ i ∈ risks S A T j, ((loss D S A a T j i).card : ℝ) := by
    unfold z
    exact_mod_cast loss_union D S A a T j
  change z ≤ _
  linarith

theorem surviving (v : ∀ t, (D t).Nonempty)
    (u : ∀ j ∈ U, ∑ i ∈ uses S A j, risk D (S i) ≤ 1/4)
    (a : I → J → ℕ) (g : T ⊆ U) (t : W ⊆ T) :
    ((safe D S A a W).card : ℝ) ≤ (safe D S A a T).card * (4/3 : ℝ)^(T.card - W.card) := by
  induction T using Finset.strongInductionOn generalizing W with
  | _ T ih =>
    rcases eq_or_ssubset_of_subset t with rfl | l
    · simp
    obtain ⟨j,m⟩ := sdiff_nonempty.mpr l.2
    obtain ⟨m,n⟩ := mem_sdiff.mp m
    have q {V : Finset J} (h : V ⊆ T.erase j) := ih (T.erase j) (erase_ssubset m) ((erase_subset _ _).trans g) h
    have s : W ⊆ T.erase j := fun t h => mem_erase.mpr ⟨fun e => n (e ▸ h),l.1 h⟩
    have b := loss_sum (T:=T) (a:=a) v (u j (g m)) (fun _ w => q w)
    have e : T.card - W.card = 1 + ((T.erase j).card - W.card) := by
      have := card_erase_add_one m
      have := card_le_card s
      omega
    apply (q s).trans
    rw [e,pow_add,pow_one,←mul_assoc]
    exact mul_le_mul_of_nonneg_right b (by positivity)


theorem quiet (v : ∀ t, (D t).Nonempty)
    (u : ∀ j ∈ U, ∑ i ∈ uses S A j, risk D (S i) ≤ 1/4)
    (a : I → J → ℕ) (g : ∀ i ∈ A, (S i).Nonempty ∧ S i ⊆ U) :
    ∃ x : J → ℕ, (∀ j, x j ∈ D j) ∧ ∀ i ∈ A, ¬matchingRow S a i x := by
  choose x h using fun t => v t
  have b : x ∈ safe D S A a ∅ := by
    refine mem_safe.mpr ⟨h,fun i m k _ => ?_⟩
    obtain ⟨j,l⟩ := (g i m).1
    exact notMem_empty _ (k l)
  have f := surviving v u a Subset.rfl (empty_subset _)
  have w : (safe D S A a U).Nonempty := by
    by_contra x
    rw [not_nonempty_iff_eq_empty.mp x,card_empty,Nat.cast_zero,zero_mul] at f
    exact f.not_gt (by exact_mod_cast card_pos.mpr (show (safe D S A a ∅).Nonempty from ⟨_,b⟩))
  obtain ⟨y,d⟩ := w
  exact ⟨y,(mem_safe.mp d).1,fun i m => (mem_safe.mp d).2 i m (g i m).2⟩

end
end Erdos1189.Incidence
