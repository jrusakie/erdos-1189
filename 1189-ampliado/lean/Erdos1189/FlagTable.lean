import Erdos1189.FlagBucket
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

variable {rate : ℕ → ℚ → ℚ} {cost : Finset ℕ → ℚ}

/-! Optimize by processing a site once in the direction in which
the columns evolve. Height and negative mass both use monotone updates. -/

def productive (M : Machine K ℕ) (u : List ℕ) (S : Finset ℕ) :=
  (flow M S u).1 ≠ (flow M S u).2

def tag (M : Machine K ℕ) (u : List ℕ) (S : Finset ℕ) :=
  (S.card,flow M S u)

def table (M : Machine K ℕ) (k : ℕ) (cost : Finset ℕ → ℚ) :
    List ℕ → Finset (Finset ℕ)
  | [] => {∅}
  | i::u =>
    let t := table M k cost u
    keep cost (tag M (i::u)) ((t ∪ t.image (insert i)).filter
      fun S => S.card ≤ k ∧ productive M (i::u) S)

theorem injective_keys :
    Set.InjOn (tag M u) (table M k cost u) := by
  cases u with
  | nil => simp [table,Set.InjOn]
  | cons i u =>
    intro S h T t e
    rw [table] at h t
    exact unique_key h t e

theorem legal_keys (m : S ∈ table M k cost u) : S ⊆ u.toFinset ∧ S.card ≤ k := by
  induction u generalizing S with
  | nil =>
    simp [table] at m
    simp [m]
  | cons i u ih =>
    rw [table] at m
    obtain ⟨t,h,_⟩ := mem_filter.mp (in_pool m)
    rw [List.toFinset_cons]
    refine ⟨?_,h⟩
    rcases mem_union.mp t with p|p
    · exact (ih p).1.trans (subset_insert ..)
    obtain ⟨T,l,rfl⟩ := mem_image.mp p
    exact insert_subset_insert _ (ih l).1

theorem step_off (M : Machine K ℕ) (q : i ∉ S) (u : List ℕ) :
    tag M (i::u) S = (S.card,skip M i (flow M S u)) := by
  simp [tag,flow,q]

theorem step_on (M : Machine K ℕ) (e : i ∉ u) (q : i ∉ S) :
    tag M (i::u) (insert i S) = (S.card+1,allow M i (flow M S u)) := by
  simp [tag,flow,elsewhere M e,card_insert_of_notMem q]

theorem tag_parts (e : tag M u S = tag M u T) :
    S.card = T.card ∧ flow M S u = flow M T u := Prod.mk.inj e

theorem save_step (b : S.card ≤ k) (p : productive M (i::u) S)
    (m : B ∈ table M k cost u ∪ (table M k cost u).image (insert i))
    (t : tag M (i::u) B = tag M (i::u) S) (l : cost B ≤ cost S) :
    ∃ T ∈ table M k cost (i::u), tag M (i::u) T = tag M (i::u) S ∧ cost T ≤ cost S := by
  rw [table]
  obtain ⟨c,f⟩ := tag_parts t
  have a : B.card ≤ k ∧ productive M (i::u) B := by simpa [productive,c,f] using And.intro b p
  obtain ⟨T,h,s,v⟩ := saved cost (tag M (i::u)) (mem_filter.mpr ⟨m,a⟩ :
    B ∈ (table M k cost u ∪ (table M k cost u).image (insert i)).filter (fun T => T.card ≤ k ∧ productive M (i::u) T))
  exact ⟨T,h,s.trans t,v.trans l⟩

end
end Erdos1189.Flags
