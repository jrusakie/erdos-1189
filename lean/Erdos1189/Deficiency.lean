import Erdos1189.Tight

/-! A single image minimizes every entry of the sorted list, as
measured by all upper tail counts. Their values are exact Hall deficits. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G R S T : Mask} {d r t : ℕ}

def above (A : Mask) (t : ℕ) := A.filter (t < ·)
def deficit (G D : Mask) (t : ℕ) :=
  G.powerset.sup fun S => S.card - (lower S (upto D t)).card

theorem deficit_le (v : ImageOf G D A) (t : ℕ) :
    deficit G D t ≤ (above A t).card := by
  refine Finset.sup_le ?_
  intro S s
  have b : lower S A ⊆ lower S (upto D t) ∪ above A t := by
    intro d m
    obtain ⟨a,p⟩ := mem_lower.mp m
    rcases le_or_gt d t with h|h
    · exact mem_union_left _ (mem_lower.mpr ⟨mem_upto.mpr ⟨v.1 a,h⟩,p⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨a,h⟩)
  have f := (v.2.2 S s).trans ((card_le_card b).trans (card_union_le _ _))
  exact Nat.sub_le_iff_le_add.mpr (f.trans (le_of_eq (Nat.add_comm _ _)))

theorem greedy_deficit (h : Leads G D) (t : ℕ) :
    deficit G D t = (above (cheapest G D) t).card := by
  let A := cheapest G D
  let Y := A ∪ upto D t
  let R := above A t
  have m := cheapest_image h
  have l : Leads G Y := m.2.2.trans (sub_leads subset_union_left)
  have stuck : ∀ r ∈ R, ¬Leads G (Y.erase r) := by
    intro r hr
    exact cheapest_stuck (mem_filter.mp hr).1 (mem_filter.mp hr).2
  obtain ⟨S,⟨s,e⟩,u⟩ := tight_all l stuck
  have v : lower S (upto D t) ⊆ lower S Y :=
    lower_mono Subset.rfl subset_union_right
  have ds : Disjoint R (lower S (upto D t)) := by
    refine disjoint_left.mpr ?_
    intro z a b
    exact (not_lt.mpr (mem_upto.mp (mem_lower.mp b).1).2) (mem_filter.mp a).2
  have k := card_le_card (union_subset u v)
  rw [card_union_of_disjoint ds,e] at k
  refine le_antisymm (deficit_le m t) ?_
  apply le_trans _ (Finset.le_sup (f:=fun T => T.card - (lower T (upto D t)).card)
    (mem_powerset.mpr s))
  change R.card ≤ S.card - (lower S (upto D t)).card
  omega

theorem tail_split (A : Mask) (t : ℕ) :
    (upto A t).card + (above A t).card = A.card := by
  simpa only [upto,above,not_le] using
    (card_filter_add_card_filter_not (s:=A) fun d => d ≤ t)

def Earlier (A B : Mask) := A.card = B.card ∧ ∀ t, (upto B t).card ≤ (upto A t).card

theorem cheapest_earlier (v : ImageOf G D A) : Earlier (cheapest G D) A := by
  have l := v.2.2.trans (sub_leads v.1)
  have e := (cheapest_image l).2.1.trans v.2.1.symm
  refine ⟨e,fun t => ?_⟩
  have h := deficit_le v t
  rw [greedy_deficit l] at h
  have a := tail_split A t
  have b := tail_split (cheapest G D) t
  omega

theorem Earlier.item (e : Earlier A B) (h : r ≤ B.card) :
    Transport.item A r ≤ Transport.item B r := by
  have b := (item_le h).mp (le_refl _)
  exact (item_le (h.trans e.1.ge)).mpr (b.trans (e.2 _))

end Erdos1189.Transport
