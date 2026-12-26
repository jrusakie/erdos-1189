import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

/-!
# A finite matching lemma

If some nonempty collection of slots has at most as many neighbours
as slots, there is a nonempty one to which we can match all its neighbours.
We use the finite form of Hall's theorem on the box side of the relation.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos1189

variable {I Q : Type*} [Fintype I]

def neighbours (R : I → Q → Prop) (U : Finset Q) : Finset I :=
  univ.filter (fun i => ∃ q ∈ U, R i q)

@[simp] theorem mem_neighbours {R : I → Q → Prop} {U : Finset Q} {i : I} :
    i ∈ neighbours R U ↔ ∃ q ∈ U, R i q := by simp [neighbours]

theorem match_neighbours (R : I → Q → Prop) (U : Finset Q) (hu : U.Nonempty)
    (h : (neighbours R U).card ≤ U.card) :
    ∃ V : Finset Q, V ⊆ U ∧ V.Nonempty ∧
      ∃ f : ↥(neighbours R V) → Q, Function.Injective f ∧
        ∀ i, f i ∈ V ∧ R i.val (f i) := by
  let A := U.powerset.filter fun W => W.Nonempty ∧ (neighbours R W).card ≤ W.card
  have ha : U ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hu, h⟩
  obtain ⟨V, hv, hmin⟩ := exists_min_image A card ⟨U, ha⟩
  obtain ⟨hvu, hv', hnv⟩ := mem_filter.mp hv
  have hvu' := mem_powerset.mp hvu
  refine ⟨V, hvu', hv', ?_⟩
  let t (i : ↥(neighbours R V)) := V.filter (R i.val)
  suffices hh : ∀ s : Finset ↥(neighbours R V), s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
    exact ⟨f, hf, fun i => mem_filter.mp (he i)⟩
  intro s
  let T := s.biUnion t
  let W := V \ T
  have htv : T ⊆ V := biUnion_subset_iff_forall_subset.mpr fun i _ => filter_subset _ _
  have hwv : W ⊆ V := sdiff_subset
  have hcw : W.card = V.card - T.card := card_sdiff_of_subset htv
  let B := s.image Subtype.val
  have hb : B ⊆ neighbours R V := by
    intro b hb'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hb'
    exact i.property
  have hcb : B.card = s.card := card_image_of_injective s Subtype.val_injective
  have hnb : neighbours R W ⊆ neighbours R V \ B := by
    intro i hi
    obtain ⟨q, hq, hr⟩ := mem_neighbours.mp hi
    refine mem_sdiff.mpr ⟨mem_neighbours.mpr ⟨q, hwv hq, hr⟩, ?_⟩
    intro hib
    obtain ⟨b, hbs, rfl⟩ := mem_image.mp hib
    exact (mem_sdiff.mp hq).2 (mem_biUnion.mpr ⟨b, hbs, mem_filter.mpr ⟨hwv hq, hr⟩⟩)
  have hc := card_le_card hnb
  rw [card_sdiff_of_subset hb, hcb] at hc
  change s.card ≤ T.card
  by_contra! hbad
  have hbs := card_le_card hb
  have hpos : W.Nonempty := card_pos.mp (by omega)
  have hwa : W ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (hwv.trans hvu'), hpos, by omega⟩
  have hs : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hs
  obtain ⟨q, hq, hri⟩ := mem_neighbours.mp i.property
  have ht : T.Nonempty := ⟨q, mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hq, hri⟩⟩⟩
  have := hmin W hwa
  have := card_pos.mpr ht
  omega

end Erdos1189
