import Erdos1189.IbData

/-! If there are fewer users than letters, even the ambient users miss
a letter. On that slice every hit must come from an unaffected row. -/
namespace Erdos1189.Rapid.Ib
open Finset Incidence

variable {I J : Type} [DecidableEq I] [DecidableEq J] {S : I → Finset J}
    {D : J → Finset ℕ} {U : Finset J} {A B : Finset I} {j : J}

private theorem from_smaller (m : j ∈ U) (l : (users S A j).card < (D j).card)
    (w : Win D S U B) : Win D S (U.erase j) (B \ users S A j) := by
  obtain ⟨a,ok,full⟩ := w
  have cap : ((users S A j).image (fun i => a i j)).card < (D j).card :=
    card_image_le.trans_lt l
  obtain ⟨t,mem,free⟩ := exists_mem_notMem_of_card_lt_card cap
  refine ⟨a,fun i hi d hd => ok i (mem_sdiff.mp hi).1 d (mem_erase.mp hd).2,?_⟩
  intro x hx
  let z := Function.update x j t
  have valid : ∀ d ∈ U, z d ∈ D d := by
    intro d hd
    by_cases e : d = j
    · subst d
      simpa only [z,Function.update_self] using mem
    simpa only [z,Function.update_of_ne e] using hx d (mem_erase.mpr ⟨e,hd⟩)
  obtain ⟨i,hi,hit⟩ := full z valid
  refine ⟨i,mem_sdiff.mpr ⟨hi,?_⟩,?_⟩
  · intro hu
    have e : t = a i j := by
      simpa only [z,Function.update_self] using hit j m (mem_filter.mp hu).2
    exact free (mem_image.mpr ⟨i,hu,e.symm⟩)
  intro d hd sd
  obtain ⟨ne,hd⟩ := mem_erase.mp hd
  simpa only [z,Function.update_of_ne ne] using hit d hd sd

private theorem skipped {i : I} (b : B ⊆ A) (r : i ∈ B \ users S A j) {d : J}
    (m : d ∈ U) (g : d ∈ S i) : d ∈ U.erase j := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp r
  refine mem_erase.mpr ⟨?_,m⟩
  rintro rfl
  exact hn (mem_filter.mpr ⟨b hi,g⟩)

theorem spare_win (v : ∀ i, (D i).Nonempty) (m : j ∈ U) (b : B ⊆ A)
    (l : (users S A j).card < (D j).card) :
    Win D S U B ↔ Win D S (U.erase j) (B \ users S A j) := by
  refine ⟨from_smaller m l,?_⟩
  rintro ⟨a,ok,full⟩
  choose z hz using v
  let c (i : I) := if i ∈ B \ users S A j then a i else z
  refine ⟨c,?_,?_⟩
  · intro i _ d hd sd
    by_cases h : i ∈ B \ users S A j
    · simpa only [c,ite_eq_left h] using ok i h d (skipped b h hd sd) sd
    simpa only [c,ite_eq_right h] using hz d
  intro x hx
  obtain ⟨i,hi,hit⟩ := full x (fun d hd => hx d (mem_erase.mp hd).2)
  refine ⟨i,(mem_sdiff.mp hi).1,fun d hd sd => ?_⟩
  simpa only [c,ite_eq_left hi] using hit d (skipped b hi hd sd) sd

end Erdos1189.Rapid.Ib
