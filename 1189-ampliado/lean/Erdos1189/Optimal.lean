import Erdos1189.Arithmetic

/-! A bounded doubling rule. The empty class returns none.
No analytic threshold enters this function. -/
namespace Erdos1189.Grid
open Finset

def pick (H : ℕ → Mask) : ℕ → ℕ → Option ℕ
  | 0,x => if h : (H x).Nonempty then some ((H x).min' h) else none
  | t+1,x => if h : (H x).Nonempty then some ((H x).min' h) else pick H t (x*2)

section
variable {H : ℕ → Mask} {L : Set ℕ}
variable (exactH : ∀ {x n}, n ∈ H x ↔ n ∈ L ∧ n ≤ x)
include exactH

theorem pick_sound {t x n : ℕ} (h : pick H t x = some n) : IsLeast L n := by
  have win {y : ℕ} (hy : (H y).Nonempty) : IsLeast L ((H y).min' hy) := by
    obtain ⟨hl,hu⟩ := exactH.mp (min'_mem _ hy)
    refine ⟨hl,fun m hm => ?_⟩
    by_cases t : m ≤ y
    · exact min'_le (H y) m (exactH.mpr ⟨hm,t⟩)
    · exact hu.trans (le_of_not_ge t)
  induction t generalizing x with
  | zero =>
    rw [pick] at h
    split at h
    · exact (Option.some.inj h) ▸ win ‹_›
    · contradiction
  | succ t ih =>
    rw [pick] at h
    split at h
    · exact (Option.some.inj h) ▸ win ‹_›
    · exact ih h

theorem pick_complete {t x : ℕ} (h : ∃ n ∈ L, n ≤ x*2^t) :
    ∃ n, pick H t x = some n := by
  induction t generalizing x with
  | zero =>
    obtain ⟨n,hn,le⟩ := h
    have hu : (H x).Nonempty := ⟨n,exactH.mpr ⟨hn,by simpa using le⟩⟩
    rw [pick, dite_eq_left hu]
    exact ⟨_,rfl⟩
  | succ t ih =>
    rw [pick]
    split
    · exact ⟨_,rfl⟩
    · apply ih
      simpa only [pow_succ',mul_assoc] using h

end

def minimum (k : ℕ) : Option ℕ := pick (heights k) k (k+1)

theorem minimum_sound {k n : ℕ} (h : minimum k = some n) :
    IsLeast (largestModulus k) n :=
  pick_sound (H:=heights k) heights_iff h

theorem minimum_exact {k : ℕ} (hk : 5 ≤ k) :
    ∃ n, minimum k = some n ∧ IsLeast (largestModulus k) n := by
  have hm := sharp_maximum k hk
  have he : ∃ n ∈ largestModulus k, n ≤ (k+1)*2^k := by
    refine ⟨_,hm.1,(largest_le hm.1).trans ?_⟩
    unfold bound
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k 1)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  obtain ⟨n,hn⟩ := pick_complete (H:=heights k) heights_iff he
  exact ⟨n,hn,minimum_sound hn⟩

theorem minimum_none {k : ℕ} : minimum k = none ↔ k < 5 := by
  constructor
  · intro h
    by_contra! hk
    obtain ⟨n,he,_⟩ := minimum_exact hk
    rw [h] at he
    contradiction
  · intro hk
    cases e : minimum k with
    | none => rfl
    | some n =>
      obtain ⟨S,hi,hc,_⟩ := (minimum_sound e).1
      exact False.elim (hk.not_ge ((admissible_size k).mp ⟨S,hi,hc⟩))

theorem sharp_boundary {k n : ℕ} (h : minimum k = some n) :
    (∃ S, IsIrreducibleCoveringSet S ∧ S.card = k ∧ IsGreatest (S : Set ℕ) n) ∧
    ∀ x < n, layer k x = ∅ := by
  obtain ⟨mem,lo⟩ := minimum_sound h
  refine ⟨mem,fun x hx => eq_empty_of_forall_notMem fun S hs => ?_⟩
  obtain ⟨hi,hc,bd⟩ := layer_iff.mp hs
  have hg := isGreatest_max' S hi.1.nonempty
  exact hx.not_ge ((lo ⟨S,hi,hc,hg⟩).trans (bd _ hg.1))

theorem size_lower {k n : ℕ} (h : n ∈ largestModulus k) : k+1 ≤ n := by
  obtain ⟨S,hi,rfl,hg⟩ := h
  have hs : S ⊆ Icc 2 n := fun i h => mem_Icc.mpr ⟨hi.1.1 i h,hg.2 h⟩
  have c := card_le_card hs
  rw [Nat.card_Icc] at c
  have : 1 < n := hi.1.1 _ hg.1
  omega
end Erdos1189.Grid
