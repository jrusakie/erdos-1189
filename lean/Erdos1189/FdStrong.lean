import Erdos1189.FdTree

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}

variable {f : Probe}

/-! The three cases for an upper endpoint. Neither q nor b is used in
the algorithm. The small prefix at a node grows with k. -/

def strong (k q b : ℕ) (U D : Mask) : Prop :=
  k ≤ D.card ∧ ((Icc 2 b \ D).card < q →
    U \ D ⊆ Icc 2 (cutoff k) ∨ k + 9 * cutoff k ≤ (D \ Icc 2 (cutoff k)).card)

theorem strong.implies (h : strong k q b U D) : possible k q b U D :=
  ⟨h.1,fun e => (h.2 e).imp_right (fun z => z.trans (card_le_card sdiff_subset))⟩

theorem carve_lower (h : G.card ≤ D.card+1) (a : B ∈ carve k G n R D) :
    G.card ≤ B.2.card+1 := by
  induction n generalizing D R with
  | zero => simp [carve] at a
  | succ n ih =>
    rw [carve] at a
    split at a
    · split at a
      next y =>
        split at a
        · simp at a
        · split at a
          next l =>
            rcases mem_union.mp a with c|c
            · exact ih h c
            · have u := (Direct.yes_iff.mp y).card
              obtain ⟨e,_,_⟩ := pivot_valid y (min'_mem _ l)
              exact ih (by rw [card_erase_of_mem e]; omega) c
          · simp at a
      · obtain rfl := mem_singleton.mp a
        exact h
    · simp at a

theorem wide_child (a : edge k < D.card) (c : B ∈ zones k D R D) :
    k + 9 * cutoff k ≤ (B.2 \ Icc 2 (cutoff k)).card := by
  have t := carve_lower (Nat.le_succ D.card) c
  have h := le_card_sdiff (t:=B.2) (s:=Icc 2 (cutoff k))
  have g : (Icc 2 (cutoff k)).card ≤ cutoff k := low_card Subset.rfl
  unfold edge at a
  omega

theorem small_step (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (v : ∀ i ∈ D, 1 < i) (h : k ≤ D.card) (y : D.card ≤ edge k)
    (r : (Icc 2 b \ D).card < q) (z : (node f k D).1 = some G) :
    G = front k D := by
  simp only [node,ite_eq_right (not_lt.mpr y)] at z
  split at z
  · exact (Option.some.inj z).symm
  next b' =>
    split at z
    · contradiction
    obtain ⟨s,w,_⟩ := (first_probe t v h).2 G z
    obtain ⟨H,j,u,g⟩ := p _ (extend_cover w v s) r
    have m : ∀ i ∈ front k D, 1 < i := fun i l => v _ (mem_inter.mp l).1
    have d : H ⊆ front k D := subset_inter u (g.trans (Icc_subset_Icc_right e))
    exact (b' ((t k _ m).1.mpr (extend_cover j m d))).elim

theorem strong_child (p : Short q b) (e : b ≤ cutoff k) (t : FixedTest f)
    (v : ∀ i ∈ U, 1 < i) (s : D ⊆ U) (u : strong k q b U D)
    (z : (node f k D).1 = some G) (c : B ∈ zones k G R D) :
    strong k q b U B.2 := by
  refine ⟨(carve_sound c).1.2.2,fun r => ?_⟩
  rcases lt_or_ge (edge k) D.card with a|a
  · have eq : G = D := by simpa [node,a] using z.symm
    subst G
    exact Or.inr (wide_child a c)
  have l : (Icc 2 b \ D).card < q :=
    lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (zone_inside c))) r
  have eq := small_step p e t (fun i h => v i (s h)) u.1 a l z
  subst G
  have keep : D \ Icc 2 (cutoff k) ⊆ B.2 \ Icc 2 (cutoff k) := by
    intro i m
    obtain ⟨d,y⟩ := mem_sdiff.mp m
    have x : cutoff k < i := lt_of_not_ge fun r => y (mem_Icc.mpr ⟨v _ (s d),r⟩)
    exact mem_sdiff.mpr ⟨keep_big c (show front k D ⊆ Icc 2 (cutoff k) from
      inter_subset_right) d x,y⟩
  rcases u.2 l with h|h
  · left
    intro i m
    obtain ⟨d,y⟩ := mem_sdiff.mp m
    by_contra r'
    have m' : i ∈ D := Classical.byContradiction fun g => r' (h (mem_sdiff.mpr ⟨d,g⟩))
    exact y (mem_sdiff.mp (keep (mem_sdiff.mpr ⟨m',r'⟩))).1
  exact Or.inr (h.trans (card_le_card keep))

end
end Erdos1189.Fixed
