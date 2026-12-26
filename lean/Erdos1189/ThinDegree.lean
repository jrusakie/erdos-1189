import Erdos1189.ColorLoss
/-! A domain-sensitive degree bound from cardinality and the proper Hall inequalities. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

theorem projected_bound (p : Proper D S A U) (v : ∀ i, (D i).Nonempty)
    (w : Win D S U A) (u : U.Nonempty) :
    ∃ j ∈ U, (uses S A j).card + 2 ≤ (D j).card + 2*(A.card - capacity D U) := by
  suffices ∀ z : ℕ, ∀ {D : J → Finset ℕ} {U : Finset J} {A : Finset I},
      U.card + A.card ≤ z → Proper D S A U → (∀ i, (D i).Nonempty) →
      Win D S U A → U.Nonempty →
      ∃ j ∈ U, (uses S A j).card + 2 ≤ (D j).card + 2*(A.card - capacity D U) from
    this _ le_rfl p v w u
  clear p v w u
  intro z
  induction z with
  | zero =>
    intro D U A h _ _ _ u
    have := card_pos.mpr u
    omega
  | succ z ih =>
    intro D U A h p v w u
    have more := enough p v w
    by_cases tight : ∃ T ⊂ U, T.Nonempty ∧ (inside S A U T).card = capacity D T
    · obtain ⟨T,g,n,e⟩ := tight
      have m := inside_rows S A U T
      have l := cap_add D g.1
      have h' : (U \ T).card + (rows S A (U \ T)).card ≤ z := by
        have := card_pos.mpr n
        have := card_sdiff_add_card_eq_card g.1
        omega
      have n' : (U \ T).Nonempty := sdiff_nonempty.mpr g.2
      obtain ⟨j,g',e'⟩ := ih h' (tight_piece p g e) v (restrict w g.1 v (sparse_piece p g)) n'
      refine ⟨j,(mem_sdiff.mp g').1,?_⟩
      rw [uses_sub g'] at e'
      omega
    have gap : ∀ T ⊂ U, T.Nonempty → (inside S A U T).card < capacity D T :=
      fun T g n => lt_of_le_of_ne (p T g) fun e => tight ⟨T,g,n,e⟩
    by_cases live : ∃ j ∈ U, 2 ≤ (D j).card
    · obtain ⟨j,m,q⟩ := live
      by_cases good : (uses S A j).card ≤ (D j).card
      · exact ⟨j,m,by omega⟩
      obtain ⟨t,a,B,b,small,c⟩ := trim_rows w m (lt_of_not_ge good)
      have e := trim_cap q a m
      have r := trim_proper p gap q a b
      have p' := trim_pos q v t
      have x := enough r p' c
      obtain ⟨i,f,y⟩ := ih (by omega : U.card+B.card ≤ z) r p' c u
      have l : (trim D j t i).card ≤ (D i).card := by
        unfold trim
        split
        · exact card_le_card (erase_subset _ _)
        · exact le_rfl
      have := uses_bound b S i
      exact ⟨i,f,by omega⟩
    · push Not at live
      have empty : capacity D U = 0 := sum_eq_zero fun j m => by have := live j m; omega
      obtain ⟨j,m⟩ := u
      have a : (uses S A j).card ≤ A.card := card_filter_le _ _
      have := card_pos.mpr (v j)
      exact ⟨j,m,by omega⟩

end
end Erdos1189.Incidence
