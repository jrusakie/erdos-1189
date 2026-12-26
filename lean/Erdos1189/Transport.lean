import Mathlib.Combinatorics.Hall.Finite
import Erdos1189.Arithmetic

/-! Divisibility matching. All tests are finite rank inequalities.
The codomain need not consist of divisors of a prescribed period. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C S : Mask} {d x : ℕ}

def lower (A B : Mask) := B.filter fun b => ∃ a ∈ A, b ∣ a

theorem mem_lower {b : ℕ} : b ∈ lower A B ↔ b ∈ B ∧ ∃ a ∈ A, b ∣ a := mem_filter

def Leads (A B : Mask) := ∀ T ∈ A.powerset, T.card ≤ (lower T B).card
instance (A B) : Decidable (Leads A B) := by
  unfold Leads
  infer_instance

def Route (A B : Mask) (f : ℕ → ℕ) :=
  Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B ∧ f a ∣ a

theorem Route.leads {f} (h : Route A B f) : Leads A B := by
  intro T ht
  have sub := mem_powerset.mp ht
  apply card_le_card_of_injOn f
  · intro a ha
    exact mem_lower.mpr ⟨(h.2 a (sub ha)).1,a,ha,(h.2 a (sub ha)).2⟩
  · exact h.1.mono (show (T : Set ℕ) ⊆ A from sub)

theorem Leads.route (h : Leads A B) : ∃ f, Route A B f := by
  let R (i : A) := B.filter (· ∣ i.val)
  have hc : ∀ F : Finset A, F.card ≤ (F.biUnion R).card := by
    intro F
    have sub : F.image (fun i : A => i.val) ⊆ A :=
      fun _ e => by obtain ⟨i,_,rfl⟩ := mem_image.mp e; exact i.property
    have hh := h _ (mem_powerset.mpr sub)
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    refine hh.trans (card_le_card ?_)
    intro b hb
    obtain ⟨bb,a,ha,dv⟩ := mem_lower.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨bb,dv⟩⟩
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hc
  let f (a : ℕ) := if ha : a ∈ A then g ⟨a,ha⟩ else 0
  have eq (a : ℕ) (ha : a ∈ A) : f a = g ⟨a,ha⟩ := dite_eq_left ha
  refine ⟨f,?_,fun a ha => ?_⟩
  · intro a ha b hb e
    rw [eq a ha,eq b hb] at e
    exact congrArg Subtype.val (inj e)
  · rw [eq a ha]
    exact mem_filter.mp (ok ⟨a,ha⟩)

theorem sub_leads (h : A ⊆ B) : Leads A B :=
  Route.leads (f:=id) ⟨Set.injOn_id _,fun _ ha => ⟨h ha,dvd_refl _⟩⟩

theorem Leads.card (h : Leads A B) : A.card ≤ B.card :=
  (h _ (mem_powerset.mpr Subset.rfl)).trans (card_le_card (filter_subset _ _))

theorem Leads.trans (h : Leads A B) (g : Leads B C) : Leads A C := by
  obtain ⟨f,hf,wf⟩ := h.route
  obtain ⟨r,hr,wr⟩ := g.route
  exact Route.leads (f:=r ∘ f)
    ⟨hr.comp hf (fun a ha => (wf a ha).1),fun a ha => ⟨(wr _ (wf a ha).1).1,
      (wr _ (wf a ha).1).2.trans (wf a ha).2⟩⟩

/-- Cancel the common labels. Hall's inequalities remain true on the differences. -/
theorem Leads.cancel (h : Leads A B) : Leads (A \ B) (B \ A) := by
  intro T ht
  have sub := mem_powerset.mp ht
  let E := lower T B ∩ A
  have dis : Disjoint T E := disjoint_left.mpr fun _ e mem =>
    (mem_sdiff.mp (sub e)).2 (mem_lower.mp (mem_inter.mp mem).1).1
  have test : T ∪ E ⊆ A := union_subset (sub.trans sdiff_subset) inter_subset_right
  have more := h _ (mem_powerset.mpr test)
  rw [card_union_of_disjoint dis] at more
  have inc : lower (T ∪ E) B ⊆ lower T (B \ A) ∪ E := by
    intro b hb
    obtain ⟨bb,a,ha,dv⟩ := mem_lower.mp hb
    have hx : ∃ d ∈ T, b ∣ d := by
      rcases mem_union.mp ha with m|m
      · exact ⟨a,m,dv⟩
      obtain ⟨_,d,hd,z⟩ := mem_lower.mp (mem_inter.mp m).1
      exact ⟨d,hd,dv.trans z⟩
    by_cases ba : b ∈ A
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_lower.mpr ⟨bb,hx⟩,ba⟩)
    · exact mem_union_left _ (mem_lower.mpr ⟨mem_sdiff.mpr ⟨bb,ba⟩,hx⟩)
  exact Nat.le_of_add_le_add_right (more.trans ((card_le_card inc).trans (card_union_le _ _)))


theorem Leads.normal (h : Leads A B) :
    ∃ f, Route A B f ∧ (∀ b ∈ A, b ∈ B → f b = b) ∧ (∀ a ∈ A, a ∉ B → f a ∉ A) := by
  obtain ⟨g,inj,ok⟩ := h.cancel.route
  let f (a : ℕ) := if a ∈ B then a else g a
  have move (a : ℕ) (ha : a ∈ A) (na : a ∉ B) : f a ∉ A := by
    rw [show f a = g a by exact ite_eq_right na]
    exact (mem_sdiff.mp (ok a (mem_sdiff.mpr ⟨ha,na⟩)).1).2
  refine ⟨f,⟨?_,?_⟩,fun a _ hb => ite_eq_left hb,move⟩
  · intro a ha b hb e
    by_cases ma : a ∈ B
    · by_cases mb : b ∈ B
      · simpa only [f,ite_eq_left ma,ite_eq_left mb] using e
      · have ne := move b hb mb
        rw [← e,show f a = a from ite_eq_left ma] at ne
        exact False.elim (ne ha)
    · by_cases mb : b ∈ B
      · have : f a = b := e.trans (ite_eq_left mb)
        exact False.elim (move a ha ma (this.symm ▸ hb))
      · apply inj (show a ∈ A \ B from mem_sdiff.mpr ⟨ha,ma⟩)
          (show b ∈ A \ B from mem_sdiff.mpr ⟨hb,mb⟩)
        simpa only [f,ite_eq_right ma,ite_eq_right mb] using e
  · intro a ha
    by_cases ma : a ∈ B
    · rw [show f a = a from ite_eq_left ma]
      exact ⟨ma,dvd_refl _⟩
    · rw [show f a = g a from ite_eq_right ma]
      have h := ok a (mem_sdiff.mpr ⟨ha,ma⟩)
      exact ⟨(mem_sdiff.mp h.1).1,h.2⟩

theorem Route.induced {f : ℕ → ℕ} (h : Route A B f) (hc : IsCoveringSet A)
    (pos : ∀ b ∈ B, 1 < b) : IsCoveringSet (A.image f) := by
  obtain ⟨a,ok⟩ := hc.2
  let r (d : ℕ) := if hd : d ∈ A.image f then a (Classical.choose (mem_image.mp hd)) else 0
  have back (d : ℕ) (hd : d ∈ A) : r (f d) = a d := by
    have mem := mem_image_of_mem f hd
    rw [show r (f d) = _ from dite_eq_left mem]
    have prop := Classical.choose_spec (mem_image.mp mem)
    exact congrArg a (h.1 prop.1 hd prop.2)
  refine ⟨?_,r,fun z => ?_⟩
  · intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    exact pos _ (h.2 d hd).1
  · obtain ⟨d,hd,hit⟩ := ok z
    refine ⟨_,mem_image_of_mem f hd,?_⟩
    rw [back d hd]
    exact hit.of_dvd (by exact_mod_cast (h.2 d hd).2)

theorem Leads.transfer (h : Leads A B) (hc : IsCoveringSet A) (pos : ∀ b ∈ B, 1 < b) :
    ∃ T ⊆ B, T.card = A.card ∧ IsCoveringSet T := by
  obtain ⟨f,r⟩ := h.route
  exact ⟨A.image f, image_subset_iff.mpr (fun d hd => (r.2 d hd).1),
    card_image_of_injOn r.1,r.induced hc pos⟩

end Erdos1189.Transport
