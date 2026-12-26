import Erdos1189.ShellShort

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}


variable {q b : ℕ} {U G : Mask} {B : Rect}

theorem keep_big (t : B ∈ carve k G n R D) (s : G ⊆ Icc 2 b) {i : ℕ}
    (l : i ∈ D) (h : b < i) : i ∈ B.2 := by
  induction n generalizing D R with
  | zero => simp [carve] at t
  | succ n ih =>
    rw [carve] at t
    split at t
    · split at t
      next y =>
        split at t
        · simp at t
        · split at t
          next a =>
            rcases mem_union.mp t with p|p
            · exact ih p l
            obtain ⟨_,_,d,m,r⟩ := pivot_valid y (min'_mem _ a)
            have u := Nat.le_of_dvd (show 0 < d by have := (mem_Icc.mp (s m)).1; omega) r
            have v := u.trans (mem_Icc.mp (s m)).2
            exact ih p (mem_erase.mpr ⟨ne_of_gt (v.trans_lt h),l⟩)
          · simp at t
      · obtain rfl := mem_singleton.mp t
        exact l
    · simp at t

def Rare (k q b : ℕ) (U D : Mask) :=
  k ≤ D.card ∧ ((Icc 2 b \ D).card < q → U \ D ⊆ Icc 2 b)

theorem to_child (p : Short q b) (c : b ≤ k) (v : ∀ i ∈ U, 1 < i)
    (s : D ⊆ U) (t : Rare k q b U D)
    (z : Grid.Stream.query k D = some G) (l : B ∈ zones k G R D) :
    Rare k q b U B.2 := by
  refine ⟨(carve_sound l).1.2.2,fun e i a => ?_⟩
  have u : (Icc 2 b \ D).card < q :=
    lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (zone_inside l))) e
  obtain ⟨y,g⟩ := mem_sdiff.mp a
  by_cases r : i ∈ D
  · have d := small_answer p c (fun _ m => v _ (s m)) u z
    exact mem_Icc.mpr ⟨v _ y,le_of_not_gt (fun h => g (keep_big l d r h))⟩
  exact t.2 u (mem_sdiff.mpr ⟨y,r⟩)

def restricted (k q b : ℕ) (U : Mask) := U.powerset.filter fun D => Rare k q b U D

theorem rare_only (p : Short q b) (c : b ≤ k) (v : ∀ i ∈ U, 1 < i)
    (s : D ⊆ U) (t : Rare k q b U D) :
    chargeTree (fun _ => 1) k n R D =
      chargeTree (fun A => if Rare k q b U A then 1 else 0) k n R D := by
  induction n generalizing R D with
  | zero => rfl
  | succ n ih =>
    rw [chargeTree,chargeTree,ite_eq_left t]
    split
    · rfl
    next G z =>
      split
      · rfl
      · congr 1
        exact sum_congr rfl fun _ l => ih ((zone_inside l).trans s) (to_child p c v s t z l)

theorem rare_count (p : Short q b) (c : b ≤ k) (v : k ≤ (Hull.stockAt x).card) :
    queries k x ≤ (restricted k q b (Hull.stockAt x)).card := by
  let w (A : Mask) := if Rare k q b (Hull.stockAt x) A then 1 else 0
  have r : Rare k q b (Hull.stockAt x) (Hull.stockAt x) := ⟨v,fun _ => by simp⟩
  rw [queries,rare_only p c (Hull.valid x) Subset.rfl r]
  refine (chargeTree_le w (Hull.valid x) (empty_subset _) _ _).trans ?_
  have sub : Tiling.band ∅ (Hull.stockAt x) ⊆ (Hull.stockAt x).powerset :=
    fun _ e => mem_powerset.mpr (Tiling.mem_band.mp e).2
  refine (sum_le_sum_of_subset (f:=w) sub).trans ?_
  simp only [w,←sum_filter,sum_const,smul_eq_mul,mul_one,restricted,le_refl]

end
end Erdos1189.Shell
