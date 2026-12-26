import Erdos1189.FqScope
import Erdos1189.FoPairs

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

open Filter

variable {k x n j q L : ℕ} {S A D H : Mask} {c : Piece → ℕ}
    {a : Grid.Choice} {o : Option ℕ}

/-! A point's set of hits is not used as an index. Even constructing
that set would not give any of the k-subsets, asymptotically. -/

def hitSet (S : Mask) (a : Grid.Choice) (x : ℕ) := S.filter fun d => x % d = a d

theorem no_double (s : separated S a) :
    ∀ d ∈ hitSet S a x, 3 ≤ d → 2*d ∉ hitSet S a x := by
  intro d h g y
  obtain ⟨m,u⟩ := mem_filter.mp h
  obtain ⟨r,v⟩ := mem_filter.mp y
  exact separated_hits s d m g r u v

def trial (k : ℕ) (D S : Mask) (a : Grid.Choice) :=
  S ⊆ D ∧ (separated S a ∨
    ∃ i : Piece, ∃ P ∈ parts k D i,
      S ⊆ (D \ block k D i) ∪ P ∨ S ⊆ (D \ block k D i) ∪ (block k D i \ P))

theorem safe_trial (h : a ∈ safeMarks k D c) (s : S ⊆ D) : trial k D S a :=
  ⟨s,.inl (separated_restrict (mem_safeMarks.mp h).1 s fun _ _ => rfl)⟩

theorem hit_saving :
    ∀ᶠ k : ℕ in atTop, ∀ D ∈ (safeRun k).2, ∀ S a, trial k D S a → ∀ x,
      (hitSet S a x).card + threshold k / 2 < k := by
  filter_upwards [pair_gap_strong,threshold_small 200,cutoff_small 40,eventually_ge_atTop 5]
    with k h l r y
  rw [run_same]
  intro D t S a s x
  have b : hitSet S a x ⊆ S := filter_subset _ _
  obtain ⟨z,e,_⟩ := fixed_inside y t
  rcases s with ⟨d,v|f⟩
  · have g := h _ (b.trans (d.trans z)) (no_double v)
    omega
  · obtain ⟨i,P,p,v⟩ := f
    obtain ⟨m,u,w⟩ := mem_parts.mp p
    have d₁ := card_sdiff_add_card_eq_card (show block k D i ⊆ D from filter_subset _ _)
    have d₂ := card_sdiff_add_card_eq_card m
    unfold edge at e
    rcases v with v|v
    · have a₁ := (card_le_card (b.trans v)).trans (card_union_le _ _)
      omega
    · have a₁ := (card_le_card (b.trans v)).trans (card_union_le _ _)
      omega

end
end Erdos1189.Fixed
