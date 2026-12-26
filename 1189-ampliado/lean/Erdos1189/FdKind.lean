import Erdos1189.FdBill
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

/-! A scan is either on the initial small labels or has at least k
rows. All its labels lie in the final, individually attainable pool. -/

def kind (k : ℕ) (D : Mask) := k ≤ D.card ∨ D ⊆ Icc 2 (cutoff k)

theorem fall_big (e : D.card+1 = k+n) (h : A ∈ (fall f k n D).2) : k ≤ A.card := by
  induction n generalizing D with
  | zero => simp [fall] at h
  | succ n ih =>
    simp only [fall] at h
    split at h
    · split at h
      next b =>
        rcases Multiset.mem_cons.mp h with r|a
        · subst A
          omega
        · have g := (mem_filter.mp (min'_mem _ b)).1
          have u := card_pos.mpr ⟨_,g⟩
          apply ih _ a
          rw [card_erase_of_mem g]
          omega
      · obtain rfl := Multiset.mem_singleton.mp h
        omega
    · obtain rfl := Multiset.mem_singleton.mp h
      omega

theorem node_kind (y : k ≤ D.card) (h : A ∈ (node f k D).2) : kind k A := by
  simp only [node] at h
  split at h
  · simp at h
  · split at h
    · obtain rfl := Multiset.mem_singleton.mp h
      exact Or.inr inter_subset_right
    · rcases Multiset.mem_cons.mp h with r|a
      · subst A
        exact Or.inr inter_subset_right
      exact Or.inl (fall_big (by omega) a)

theorem tree_kind (y : k ≤ D.card) (h : A ∈ (tree f k n R D).2) : kind k A := by
  induction n generalizing D R with
  | zero => simp [tree] at h
  | succ n ih =>
    rw [tree] at h
    dsimp only at h
    split at h
    · exact node_kind y h
    · split at h
      · exact node_kind y h
      · rcases Multiset.mem_add.mp h with e|e
        · exact node_kind y e
        obtain ⟨B,t,a⟩ := Multiset.mem_sum.mp e
        exact ih (carve_sound t).1.2.2 a

theorem attempt_inside (h : A ∈ (attempt f k x).2) :
    A ⊆ Hull.stockAt x ∧ A.card ≤ edge k ∧ kind k A := by
  simp only [attempt] at h
  split at h
  next v =>
    obtain ⟨u,w⟩ := tree_inside h
    exact ⟨u,w,tree_kind v.1 h⟩
  · simp at h

theorem loop_inside (t : FixedTest f) (l : 5 ≤ k) (v : m ∈ largestModulus k)
    (s : x ≤ m) (h : A ∈ (loop f k n x).2) :
    A ⊆ Hull.stockAt m ∧ A.card ≤ edge k ∧ kind k A := by
  induction n generalizing x with
  | zero => simp [loop] at h
  | succ n ih =>
    have h₁ (r : A ∈ (attempt f k x).2) : A ⊆ Hull.stockAt m ∧ A.card ≤ edge k ∧ kind k A :=
      ⟨(attempt_inside r).1.trans (pool_mono s),(attempt_inside r).2⟩
    rw [loop] at h
    dsimp only at h
    split at h
    next z =>
      rcases Multiset.mem_add.mp h with a|a
      · exact h₁ a
      have lt : x < m := s.lt_of_ne (by rintro rfl; exact done_at t l v z)
      exact ih lt a
    · exact h₁ h

theorem fixed_inside (l : 5 ≤ k) (h : A ∈ (fixedRun k).2) :
    A ⊆ finalStock k ∧ A.card ≤ edge k ∧ kind k A := by
  have v := (Dense.answer_least l).1
  rw [fixedRun,ite_eq_left l] at h
  exact loop_inside scan_ok l v (le_trans (by omega : 1 ≤ k+1) (size_lower v)) h

theorem final_size (l : 5 ≤ k) : k ≤ stock k := (birth (Dense.answer_least l).1).1

theorem final_range : ∀ᶠ k : ℕ in atTop, finalStock k ⊆ Icc 1 (4*k) := by
  have base : (1-Real.log 2)⁻¹ < 4 := by
    have d := Real.log_two_lt_d9
    rw [inv_lt_iff_one_lt_mul₀ (by linarith : 0 < 1-Real.log 2)]
    linarith
  filter_upwards [Dense.asymptotic_minimum.eventually (gt_mem_nhds base),eventually_gt_atTop 0]
    with k h p
  change (((erdos_1189.parts.ii.answer k).1 : ℕ):ℝ) / k < 4 at h
  rw [div_lt_iff₀ (by positivity)] at h
  have u : (erdos_1189.parts.ii.answer k).1 < 4*k := by exact_mod_cast h
  intro i r
  obtain ⟨y,z⟩ := mem_Icc.mp (mem_filter.mp r).1
  exact mem_Icc.mpr ⟨by omega,z.trans u.le⟩

end
end Erdos1189.Fixed
