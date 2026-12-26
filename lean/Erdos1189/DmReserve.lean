import Erdos1189.DmTail

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Reserve pairs from two disjoint interior strips. -/

def box (D : ℕ) := Ico (210*D) (220*D) ×ˢ Ico (230*D) (240*D)
def both (p : ℕ × ℕ) : BandSet := {p.1,p.2}
def reserve (D : ℕ) : Pattern := (box D).image both

variable {z y : ℕ × ℕ}

theorem mem_box : z ∈ box D ↔ (210*D ≤ z.1 ∧ z.1 < 220*D) ∧
    (230*D ≤ z.2 ∧ z.2 < 240*D) := by
  rw [box,mem_product,mem_Ico,mem_Ico]

theorem strict_box (m : z ∈ box D) : z.1 < z.2 := by
  have t := mem_box.mp m
  omega

theorem mem_both : i ∈ both z ↔ i = z.1 ∨ i = z.2 := by rw [both,mem_insert,mem_singleton]

theorem inj_both (D : ℕ) : Set.InjOn both (↑(box D)) := by
  intro z m y u w
  have l := strict_box m
  have t := strict_box u
  have g : z.1 = y.1 ∨ z.1 = y.2 := mem_both.mp (w ▸ (mem_both.mpr (Or.inl rfl) : z.1 ∈ both z))
  have b : z.2 = y.1 ∨ z.2 = y.2 := mem_both.mp (w ▸ (mem_both.mpr (Or.inr rfl) : z.2 ∈ both z))
  exact Prod.ext (by omega) (by omega)

theorem reserve_card (D : ℕ) : (reserve D).card = 10*D * (10*D) := by
  rw [reserve,card_image_of_injOn (inj_both D),box,card_product,Nat.card_Ico,Nat.card_Ico]
  rw [show 220*D-210*D = 10*D by omega,show 240*D-230*D = 10*D by omega]

theorem box_allowed (d : 100 ≤ D) (u : z ∈ box D) (m : i ∈ both z) :
    Allowed D i := by
  have q := mem_box.mp u
  rw [mem_both] at m
  unfold Allowed
  omega

theorem both_card (u : z ∈ box D) : (both z).card = 2 := card_pair (strict_box u).ne

theorem box_first (d : 100 ≤ D) (u : z ∈ box D) : First D (both z) := by
  have q := mem_box.mp u
  refine ⟨⟨⟨z.1,mem_both.mpr (Or.inl rfl)⟩,fun i m => ?_⟩,fun w t e => ?_⟩
  · rw [edge,both,score_pair (strict_box u).ne]
    rw [mem_both] at m
    omega
  · have h := cross_length e (fun _ m => box_allowed d u (t.1 m))
    have g := card_lt_card t
    rw [both_card u] at g
    omega

theorem reserve_sub (b : B ≤ D) (d : 100 ≤ D) : reserve D ⊆ deck B D := by
  intro v m
  obtain ⟨z,u,rfl⟩ := mem_image.mp m
  have q := mem_box.mp u
  refine mem_deck.mpr ⟨?_,box_first d u,fun _ e => box_allowed d u e,?_⟩
  · intro i e
    rw [mem_both] at e
    rw [grid,mem_Ico]
    omega
  · rw [both_card u,both,score_pair (strict_box u).ne]
    omega

theorem reserve_pairs {V : Pattern} (r : reserve D ⊆ V) : reserve D ⊆ pairs D V := by
  intro v m
  refine mem_filter.mpr ⟨r m,?_⟩
  obtain ⟨z,u,rfl⟩ := mem_image.mp m
  have q := mem_box.mp u
  refine ⟨both_card u,fun i e => ?_⟩
  rw [mem_both] at e
  omega

end
end Erdos1189.Dense.GridMass
