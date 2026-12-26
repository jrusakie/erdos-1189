import Erdos1189.DmCross

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! The candidate family. Admissible subfamilies may be thinned later. -/

def deck (B D : ℕ) : Pattern :=
  (grid B D).powerset.filter (fun v =>
    First D v ∧ (∀ i ∈ v, Allowed D i) ∧ score v + 3*v.card + 100 ≤ 600*D)

theorem mem_deck :
    v ∈ deck B D ↔ v ⊆ grid B D ∧ First D v ∧
      (∀ i ∈ v, Allowed D i) ∧ score v + 3*v.card + 100 ≤ 600*D := by
  rw [deck,mem_filter,mem_powerset]

theorem deck_length (m : v ∈ deck B D) : 2 ≤ v.card :=
  cross_length (mem_deck.mp m).2.1.1 (mem_deck.mp m).2.2.1

theorem deck_good (t : 100 ≤ B) (d : 100 ≤ D) {V : Pattern} (s : V ⊆ deck B D) :
    Good D V := by
  refine ⟨d,fun _ m => deck_length (s m),?_,fun _ m => (mem_deck.mp (s m)).2.2.2,?_,
    fun _ m => cross_small (mem_deck.mp (s m)).2.1.1 (deck_length (s m)),?_,?_⟩
  · intro v m i e
    obtain ⟨u,_,h,_⟩ := mem_deck.mp (s m)
    exact ⟨t.trans (mem_Ico.mp (u e)).1,h i e⟩
  · intro v m i e
    have g := (mem_deck.mp (s m)).2.1.1.2 i e
    exact (by unfold edge; omega : 600*D + 100 ≤ edge D).trans g
  · intro v m w y g
    apply Subset.antisymm g
    by_contra f
    exact (mem_deck.mp (s y)).2.1.2 v ⟨g,f⟩ (mem_deck.mp (s m)).2.1.1
  · intro v m z i e t j u
    exact first_lone (mem_deck.mp (s m)).2.1 (mem_deck.mp (s m)).2.2.1 z e t u

theorem deck_dichotomy (e : v ⊆ grid B D) (o : ∀ i ∈ v, Allowed D i)
    (f : Far K v) (t : v.card ≤ K) :
    (∃ w ∈ deck B D, w ⊆ v) ∨ (edge D:ℝ) ≤ (2:ℝ)^K * ((edge D:ℝ) - score v) := by
  by_cases m : ∃ w ⊆ v, Cross D w
  · obtain ⟨w,r,h⟩ := choose_first m
    have q : ∀ i ∈ w, Allowed D i := fun i b => o i (r b)
    have g := cross_length h.1 q
    have a : Far K w := fun i y j z => f i (r y) j (r z)
    refine Or.inl ⟨w,mem_deck.mpr ⟨r.trans e,h,q,?_⟩,r⟩
    exact first_residual h g ((card_le_card r).trans t) a
  push Not at m
  have g := uncrossed D v m
  have b : 0 ≤ (edge D:ℝ) - score v :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans g) (by positivity)
  exact Or.inr (g.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) t) b))

theorem occupied_lt (u : a ∈ smooth (n^(600*D))) (t : 1 < n) (r : i ∈ occupied v n a) :
    i < 300*D := by
  obtain ⟨p,h,m⟩ := (occupied_iff.mp r).2
  obtain ⟨⟨g,_⟩,l⟩ := band_mem.mp h
  have f := (mem_filter.mp u).2 p l m
  by_contra! e
  have z := (pow_le_pow_right₀ t.le e).trans_lt g
  rw [show 600*D = 300*D*2 by omega,pow_mul] at f
  exact f.not_gt (Nat.pow_lt_pow_left z (by decide))

end
end Erdos1189.Dense.GridMass
