import Erdos1189.LcAnswer
import Erdos1189.FhGrowth

/-! Any stable large subset of any winner which loses on its front.
Meeting all global transversals in a bounded segment also suffices. -/
namespace Erdos1189.Sieved.Meter.Census
open Finset Filter Grid Fixed Shell
open scoped Classical
noncomputable section

def shadow (k b : ℕ) :=
  (layers (finalStock k) k).filter (fun A =>
    ∃ D : Mask, A ⊆ D ∧ (∀ i ∈ D, 1 < i) ∧
      avoids (Icc 2 b \ D) ∧ ¬ IsCoveringSet (front k D))

variable {k q b : ℕ} {A D : Mask}

theorem win_mem (m : A ∈ layers (finalStock k) k) (s : A ⊆ D)
    (w : IsCoveringSet D) (u : ¬IsCoveringSet (front k D)) :
    A ∈ shadow k b :=
  mem_filter.mpr ⟨m,D,s,w.1,
    ⟨D,w,disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h⟩,u⟩

theorem obstruction (m : A ∈ layers (finalStock k) k)
    (u : ¬IsCoveringSet (front k A)) (n : A ∉ shadow k b) :
    ∀ W, IsCoveringSet W → ∃ d ∈ W, d ∈ Icc 2 b ∧ d ∉ A := by
  intro W w
  by_contra v
  apply n
  have t := (mem_layers.mp m).1
  refine mem_filter.mpr ⟨m,A,Subset.rfl,fun i h => Hull.valid _ i (t h),
    ⟨W,w,disjoint_left.mpr ?_⟩,u⟩
  exact fun d h r => v ⟨d,h,mem_sdiff.mp r⟩

theorem inherits (p : Short q b) (l : b ≤ Fixed.cutoff k) :
    shadow k b ⊆ charged k q b (finalStock k) := by
  intro A h
  obtain ⟨m,D,s,v,⟨W,w,o⟩,u⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨m,?_⟩
  by_contra! e
  have t := (card_le_card (sdiff_subset_sdiff (Subset.refl (Icc 2 b)) s)).trans_lt e
  have x : IsCoveringSet (D ∪ W) := extend_cover w
    (fun i a => (mem_union.mp a).elim (v i) (w.1 i)) subset_union_right
  obtain ⟨G,g,y,z⟩ := p _ x ((card_le_card
    (sdiff_subset_sdiff (Subset.refl (Icc 2 b)) subset_union_left)).trans_lt t)
  apply u
  refine extend_cover g (fun i a => v i (mem_inter.mp a).1) (fun i a =>
    mem_inter.mpr ⟨?_,Icc_subset_Icc le_rfl l (z a)⟩)
  by_contra j
  exact disjoint_left.mp o ((mem_union.mp (y a)).resolve_left j)
    (mem_sdiff.mpr ⟨z a,j⟩)

theorem shadow_pay (q : ℕ) :
    ∃ b M : ℕ, 2 ≤ b ∧ ∀ᶠ k : ℕ in atTop,
      (shadow k b).card ≤ M * (level (finalStock k) (k+q)).card := by
  obtain ⟨b,g,h⟩ := short_exists q
  obtain ⟨M,p⟩ := charged_pay q b
  refine ⟨b,M,g,?_⟩
  filter_upwards [cutoff_large b,p] with k l e
  refine le_trans (card_le_card (inherits h l)) (le_trans ?_ e)
  have a : ∑ _A ∈ charged k q b (finalStock k), 1 ≤
      ∑ A ∈ charged k q b (finalStock k), Fc.charge k A := by
    refine sum_le_sum fun A m => ?_
    have t := (mem_layers.mp (mem_filter.mp m).1).2.1
    unfold Fc.charge
    omega
  simpa only [sum_const,smul_eq_mul,mul_one] using a

theorem shadow_small (q : ℕ) : ∃ b : ℕ, 2 ≤ b ∧ ∀ L : ℕ,
    ∀ᶠ k : ℕ in atTop,
      L * (shadow k b).card < (level (finalStock k) (k+q)).card := by
  obtain ⟨b,M,t,g⟩ := shadow_pay (q+1)
  refine ⟨b,t,fun L => ?_⟩
  filter_upwards [g,level_small q (L*M)] with k a b
  rw [← add_assoc] at a
  exact (Nat.mul_le_mul_left L a).trans_lt (by rwa [← mul_assoc])

end
end Erdos1189.Sieved.Meter.Census

