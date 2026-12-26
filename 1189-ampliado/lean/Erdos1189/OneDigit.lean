import Erdos1189.ReduceBlock
/-! An alphabet-sized column is eliminable, even for the full simple game of
subfamilies that can be given a covering labelling. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

theorem one_digit (r : ∀ i ∈ R, j ∈ S i) (e : R.card = (D j).card) :
    Core D S {j} R := by
  let f : ↥R ≃ ↥(D j) := Fintype.equivOfCardEq (by simpa using e)
  constructor
  · let a (i : I) (_ : J) := if h : i ∈ R then (f ⟨i,h⟩).val else 0
    refine ⟨a,?_,?_⟩
    · intro i m d l _
      obtain rfl := mem_singleton.mp l
      simpa only [a,dite_eq_left m] using (f ⟨i,m⟩).2
    · intro x h
      obtain ⟨⟨i,m⟩,s⟩ := f.surjective ⟨x j,h j (mem_singleton_self j)⟩
      refine ⟨i,m,fun d l _ => ?_⟩
      obtain rfl := mem_singleton.mp l
      simpa only [a,dite_eq_left m] using (congrArg Subtype.val s).symm
  · rintro B g ⟨a,_,h⟩
    have l : D j ⊆ B.image (fun i => a i j) := by
      intro t m
      obtain ⟨i,p,b⟩ := h (fun _ => t) (by simpa)
      exact mem_image.mpr ⟨i,p,(b j (mem_singleton_self _) (r i (g.1 p))).symm⟩
    exact (card_lt_card g).not_ge (e.le.trans ((card_le_card l).trans card_image_le))

theorem rows_one (S : I → Finset J) (A : Finset I) (j : J) :
    rows S A {j} = uses S A j := by
  ext i
  simp [rows,uses]

theorem merge_all (v : ∀ i, (D i).Nonempty) (m : j ∈ U) (b : B ⊆ A)
    (e : (uses S A j).card = (D j).card) :
    Win D S U B ↔ Win D (collapse S (uses S A j)) (U.erase j) (pack (uses S A j) B) := by
  have t : Core D S {j} (rows S A {j}) := by
    rw [rows_one]
    exact one_digit (fun _ p => (mem_filter.mp p).2) e
  simpa only [rows_one,sdiff_singleton_eq_erase] using
    compressed v (singleton_subset_iff.mpr m) b t

theorem merge_iff (v : ∀ i, (D i).Nonempty) (m : j ∈ U)
    (e : (uses S A j).card = (D j).card) :
    Core D S U A ↔ Core D (collapse S (uses S A j)) (U.erase j) (pack (uses S A j) A) := by
  have t : Core D S {j} (rows S A {j}) := by
    rw [rows_one]
    exact one_digit (fun _ p => (mem_filter.mp p).2) e
  have n : (rows S A {j}).Nonempty := by
    rw [rows_one,←card_pos,e]
    exact card_pos.mpr (v j)
  simpa only [rows_one,sdiff_singleton_eq_erase] using
    core_compressed v (singleton_subset_iff.mpr m) n t

end
end Erdos1189.Incidence
