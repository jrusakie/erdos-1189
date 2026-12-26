import Erdos1189.OneDigit
/-! Contract any column of degree equal to its alphabet size. No residue data
or search over the different contraction orders. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

theorem act_pack (a : Active S A U) (r : R ⊆ A) (s : T ⊆ U) :
    Active (collapse S R) (pack R A) T := by
  intro t m
  obtain ⟨i,h,b⟩ := a _ (s m)
  by_cases e : i ∈ R
  · exact ⟨none,mem_none.mpr r,mem_biUnion.mpr ⟨i,e,b⟩⟩
  · exact ⟨some i,mem_some.mpr ⟨h,e⟩,b⟩

theorem size_pack (r : R ⊆ A) : (pack R A).card + R.card = A.card + 1 := by
  have d : Disjoint ((A \ R).image some) {none} := by simp
  rw [pack,ite_eq_left r,card_union_of_disjoint d,card_singleton,
    card_image_of_injective _ (show Function.Injective (@some I) from fun _ _ e => Option.some.inj e),card_sdiff_of_subset r]
  have := card_le_card r
  omega

theorem reserve (v : ∀ i, (D i).Nonempty) (m : j ∈ U)
    (e : (uses S A j).card = (D j).card) :
    A.card = capacity D U + 1 ↔
      (pack (uses S A j) A).card = capacity D (U.erase j) + 1 := by
  have u := size_pack (A:=A) (R:=uses S A j) (filter_subset _ _)
  have f : capacity D (U.erase j) + ((D j).card - 1) = capacity D U :=
    sum_erase_add _ _ m
  have := card_pos.mpr (v j)
  omega

theorem eligible (h : Core D S U A) (v : ∀ i, (D i).Nonempty) (a : Active S A U)
    (e : A.card = capacity D U + 1) (u : U.Nonempty) :
    (U.filter fun j => (uses S A j).card = (D j).card).Nonempty := by
  have x := (local_bound h v Subset.rfl u a).1
  have y : (rows S A U).card ≤ A.card := card_filter_le _ _
  obtain ⟨j,m,g⟩ := tight_digit h v Subset.rfl u a (by omega)
  exact ⟨j,mem_filter.mpr ⟨m,g⟩⟩

theorem terminal : Core D S ∅ A ↔ A.card = 1 := by
  have step (B : Finset I) : Win D S ∅ B ↔ B.Nonempty := by
    constructor
    · rintro ⟨a,_,h⟩
      obtain ⟨i,m,_⟩ := h (fun _ => 0) (by simp)
      exact ⟨i,m⟩
    · rintro ⟨i,h⟩
      exact ⟨fun _ _ => 0,by simp,fun _ _ => ⟨i,h,by simp [Reads]⟩⟩
  constructor
  · intro h
    obtain ⟨i,m⟩ := (step _).mp h.1
    rcases eq_or_ssubset_of_subset (singleton_subset_iff.mpr m) with rfl | l
    · simp
    · exact (h.2 _ l ((step _).mpr (singleton_nonempty i))).elim
  · intro e
    refine ⟨(step _).mpr (card_pos.mp (by omega)),fun B s w => ?_⟩
    have := card_lt_card s
    have := card_pos.mpr ((step _).mp w)
    omega

/-- The parameter supplied by choice is just a tie breaker on the set of
eligible columns. Any tie breaker works. -/
def peel (D : J → Finset ℕ) (pick : ∀ F : Finset J, F.Nonempty → ↥F) :
    ℕ → {I : Type} → (I → Finset J) → Finset J → Finset I → Bool
  | 0, _, _, _, A => decide (A.card = 1)
  | n+1, _, S, U, A =>
    let F := U.filter fun j => (uses S A j).card = (D j).card
    if y : F.Nonempty then
      let j := (pick F y).1
      peel D pick n (collapse S (uses S A j)) (U.erase j) (pack (uses S A j) A)
    else false


theorem peel_step (pick : ∀ F : Finset J, F.Nonempty → ↥F) (v : ∀ i, (D i).Nonempty)
    (n : ℕ) {I : Type} {S : I → Finset J} {A : Finset I} {U : Finset J}
    (a : Active S A U) (l : U.card = n) :
    peel D pick n S U A = true ↔ Core D S U A ∧ A.card = capacity D U + 1 := by
  induction n generalizing I U with
  | zero =>
    obtain rfl := card_eq_zero.mp l
    simp [peel,terminal,capacity]
  | succ n ih =>
    rw [peel]
    dsimp only
    split
    next y =>
      let F := U.filter fun j => (uses S A j).card = (D j).card
      let j := (pick F y).1
      obtain ⟨m,e⟩ : j ∈ U ∧ (uses S A j).card = (D j).card :=
        mem_filter.mp (pick F y).2
      have u := act_pack a (show uses S A j ⊆ A from filter_subset _ _) (erase_subset j U)
      have b : (U.erase j).card = n := by rw [card_erase_of_mem m,l,Nat.succ_sub_one]
      exact (ih u b).trans (and_congr (merge_iff v m e).symm (reserve v m e).symm)
    next y =>
      have q : U.Nonempty := card_pos.mp (by omega)
      exact iff_of_false (by decide) fun g => y (eligible g.1 v a g.2 q)

end
end Erdos1189.Incidence
