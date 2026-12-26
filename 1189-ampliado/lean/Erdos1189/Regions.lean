import Erdos1189.Fracture

/-! Exact simultaneous avoidance by inclusion intervals. During refinement
we keep a family cofinal for inclusion. Divisibility maxima can be used
after refinement, when choosing the next test. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T : Mask} {k x : ℕ} {P F : Collection}

def regions (U : Mask) (P : Collection) : Collection :=
  if h : P.Nonempty then
    (regions U (P.erase (readOne P h))).biUnion (fracture (readOne P h))
  else {U}
termination_by P.card
decreasing_by apply card_erase_lt_of_mem; exact (readOne_info _).1

theorem regions_mem {P : Collection} {A : Mask} (m : A ∈ regions U P) : A ⊆ U ∧ ¬blockedBy P A := by
  rw [regions] at m
  split at m
  · rename_i h
    obtain ⟨B,b,f⟩ := mem_biUnion.mp m
    obtain ⟨s,n⟩ := regions_mem b
    obtain ⟨t,z⟩ := fracture_mem f
    refine ⟨t.trans s,?_⟩
    rintro ⟨C,c,g⟩
    by_cases e : C = readOne P h
    · exact z (e ▸ g)
    exact n ⟨C,mem_erase.mpr ⟨e,c⟩,g.trans (sub_leads t)⟩
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h]
    simp only [mem_singleton] at m
    simp [m,blockedBy]
termination_by P.card
decreasing_by apply card_erase_lt_of_mem; exact (readOne_info _).1

theorem regions_large {P : Collection} (s : A ⊆ U) (n : ¬blockedBy P A) :
    ∃ B ∈ regions U P, A ⊆ B := by
  rw [regions]
  split
  · rename_i h
    have forb : ¬blockedBy (P.erase (readOne P h)) A := by
      rintro ⟨C,c,g⟩
      exact n ⟨C,(mem_erase.mp c).2,g⟩
    obtain ⟨B,b,t⟩ := regions_large s forb
    obtain ⟨D,d,u⟩ := fracture_large t (show ¬Leads (readOne P h) A from
      fun l => n ⟨_,(readOne_info h).1,l⟩)
    exact ⟨D,mem_biUnion.mpr ⟨B,b,d⟩,u⟩
  · exact ⟨U,mem_singleton_self _,s⟩
termination_by P.card
decreasing_by apply card_erase_lt_of_mem; exact (readOne_info _).1

theorem regions_bound {P : Collection} (v : ∀ i ∈ U, 1 < i) (h : ∀ C ∈ P, IsIrreducibleCoveringSet C) :
    (regions U P).card ≤ 2 ^ ∑ C ∈ P, weight C := by
  rw [regions]
  split
  · rename_i g
    let B := readOne P g
    have m : B ∈ P := (readOne_info g).1
    have t : ∀ C ∈ P.erase B, IsIrreducibleCoveringSet C :=
      fun _ e => h _ (mem_erase.mp e).2
    have r := regions_bound v t
    rw [← sum_erase_add _ _ m,pow_add]
    refine (card_biUnion_le_card_mul _ _ (2^weight B) ?_).trans (Nat.mul_le_mul_right _ r)
    intro D d
    exact fracture_bound (fun i a => v i ((regions_mem d).1 a)) (h _ m)
  · rename_i g
    simp [not_nonempty_iff_eq_empty.mp g]
termination_by P.card
decreasing_by exact card_erase_lt_of_mem m

theorem Extreme.in_regions (e : Extreme U P D) : D ∈ regions U P := by
  obtain ⟨B,b,s⟩ := regions_large e.1 e.2.1
  obtain ⟨t,n⟩ := regions_mem b
  exact (e.2.2 _ t n (sub_leads s)) ▸ b

def maxima (U : Mask) (P : Collection) :=
  (regions U P).filter fun D => ∀ B ∈ regions U P, Leads D B → B = D

theorem mem_maxima : D ∈ maxima U P ↔ Extreme U P D := by
  constructor
  · intro m
    obtain ⟨d,q⟩ := mem_filter.mp m
    obtain ⟨s,n⟩ := regions_mem d
    refine ⟨s,n,fun B b z g => ?_⟩
    obtain ⟨E,e,t⟩ := regions_large b z
    have eq := q _ e (g.trans (sub_leads t))
    exact eq_of_subset_of_card_le (eq ▸ t) g.card
  · intro e
    refine mem_filter.mpr ⟨e.in_regions,fun B b g => ?_⟩
    obtain ⟨s,n⟩ := regions_mem b
    exact e.2.2 _ s n g

end Erdos1189.Transport
