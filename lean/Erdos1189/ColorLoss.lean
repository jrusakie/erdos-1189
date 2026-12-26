import Erdos1189.ThinCut
/-! Deleting a letter occurring at least twice consumes at least one unit of surplus. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

def trim (D : J → Finset ℕ) (j : J) (t : ℕ) : J → Finset ℕ :=
  fun i => if i = j then (D i).erase t else D i

theorem trim_pos (p : 2 ≤ (D j).card) (v : ∀ i, (D i).Nonempty) (t : ℕ) :
    ∀ i, (trim D j t i).Nonempty := by
  intro i
  by_cases e : i = j
  · subst i
    rw [trim,ite_eq_left rfl]
    by_cases h : t ∈ D j
    · exact card_pos.mp (by rw [card_erase_of_mem h]; omega)
    · rw [erase_eq_of_notMem h]
      exact v j
  · simpa only [trim,ite_eq_right e] using v i

theorem trim_cap {t : ℕ} (p : 2 ≤ (D j).card) (m : t ∈ D j) (g : j ∈ U) :
    capacity (trim D j t) U + 1 = capacity D U := by
  have e : capacity (trim D j t) (U.erase j) = capacity D (U.erase j) := by
    refine sum_congr rfl fun i h => ?_
    rw [trim,ite_eq_right (mem_erase.mp h).1]
  have h (f : J → Finset ℕ) :
      capacity f (U.erase j) + ((f j).card-1) = capacity f U :=
    sum_erase_add _ _ g
  rw [← h (trim _ _ _),←h D,e,trim,ite_eq_left rfl,card_erase_of_mem m]
  omega

theorem trim_proper {t : ℕ} (p : Proper D S A U)
    (r : ∀ T ⊂ U, T.Nonempty → (inside S A U T).card < capacity D T)
    (q : 2 ≤ (D j).card) (m : t ∈ D j) (sg : B ⊆ A) :
    Proper (trim D j t) S B U := by
  intro T f
  have e : inside S B U T ⊆ inside S A U T :=
    fun _ e => member_inside.mpr ⟨sg (member_inside.mp e).1,(member_inside.mp e).2⟩
  apply (card_le_card e).trans
  by_cases g : j ∈ T
  · have x := trim_cap q m g
    have := r T f ⟨j,g⟩
    omega
  · have eq : capacity (trim D j t) T = capacity D T := by
      exact sum_congr rfl fun i y => by
        rw [trim,ite_eq_right (show i ≠ j from fun u => g (u ▸ y))]
    rw [eq]
    exact p T f

theorem uses_bound (b : B ⊆ A) (S : I → Finset J) (j : J) :
    (uses S A j).card + B.card ≤ (uses S B j).card + A.card := by
  have sub : uses S A j ⊆ uses S B j ∪ (A \ B) := by
    intro i hi
    obtain ⟨a,h⟩ := mem_filter.mp hi
    by_cases m : i ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨m,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨a,m⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card b
  omega

theorem trim_rows (w : Win D S U A) (m : j ∈ U) (more : (D j).card < (uses S A j).card) :
    ∃ t ∈ D j, ∃ B ⊆ A, B.card + 2 ≤ A.card ∧ Win (trim D j t) S U B := by
  obtain ⟨a,r,c⟩ := w
  have g : Set.MapsTo (fun i => a i j) (uses S A j) (D j) :=
    fun i hi => r _ (mem_filter.mp hi).1 _ m (mem_filter.mp hi).2
  obtain ⟨u,l,h,k,n,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to more g
  let t := a u j
  let R := (uses S A j).filter fun i => a i j = t
  have f : {u,h} ⊆ R := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨l,rfl⟩,mem_filter.mpr ⟨k,e.symm⟩⟩
  have v : R ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨t,g l,A \ R,sdiff_subset,?_,a,?_,?_⟩
  · have a := card_sdiff_add_card_eq_card v
    have b := card_le_card f
    rw [card_insert_of_notMem (by simpa using n),card_singleton] at b
    omega
  · intro i hi y hy sy
    obtain ⟨d,h⟩ := mem_sdiff.mp hi
    by_cases s : y = j
    · subst y
      rw [trim,ite_eq_left rfl]
      exact mem_erase.mpr ⟨fun z => h (mem_filter.mpr ⟨mem_filter.mpr ⟨d,sy⟩,z⟩),r i d j hy sy⟩
    · simpa only [trim,ite_eq_right s] using r i d y hy sy
  · intro x l
    have ok : ∀ i ∈ U, x i ∈ D i := by
      intro i g
      have z := l i g
      unfold trim at z
      split at z
      · exact (mem_erase.mp z).2
      · exact z
    obtain ⟨i,e,d⟩ := c x ok
    refine ⟨i,mem_sdiff.mpr ⟨e,?_⟩,d⟩
    intro b
    obtain ⟨y,h⟩ := mem_filter.mp b
    have z := l j m
    rw [trim,ite_eq_left rfl] at z
    exact (mem_erase.mp z).1 ((d j m (mem_filter.mp y).2).trans h)

end
end Erdos1189.Incidence
