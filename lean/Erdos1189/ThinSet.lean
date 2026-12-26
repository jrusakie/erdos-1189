import Erdos1189.ThinDegree
/-! A constraint on every active set of coordinates. No choice of placement is input. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

theorem projection (h : Core D S U A) (b : T ⊆ U) (l : (rows S A T).Nonempty) :
    Win D S T (rows S A T) := by
  obtain ⟨⟨a,r,c⟩,s⟩ := h
  have p : A \ rows S A T ⊂ A := by
    refine ⟨sdiff_subset, fun z => ?_⟩
    obtain ⟨i,m⟩ := l
    exact (mem_sdiff.mp (z (row_mem.mp m).1)).2 m
  have q := s _ p
  have g : ¬∀ y, (∀ j ∈ U, y j ∈ D j) →
      ∃ i ∈ A \ rows S A T, Reads S U y (a i) i :=
    fun d => q ⟨a,fun i m => r i (mem_sdiff.mp m).1,d⟩
  push Not at g
  obtain ⟨y,d,e⟩ := g
  refine ⟨a,fun i m j g => r i (row_mem.mp m).1 j (b g),fun x f => ?_⟩
  let z := fun j => if j ∈ T then x j else y j
  have ok : ∀ j ∈ U, z j ∈ D j := by
    intro j m
    unfold z
    split
    · exact f j (by assumption)
    · exact d _ m
  obtain ⟨i,m,w⟩ := c _ ok
  refine ⟨i,?_,fun j k p => ?_⟩
  · by_contra v
    apply e i (mem_sdiff.mpr ⟨m,v⟩)
    intro j g a
    have n : j ∉ T := fun s => v (row_mem.mpr ⟨m,j,s,a⟩)
    simpa only [z,ite_eq_right n] using w j g a
  · simpa only [z,ite_eq_left k] using w j (b k) p

def Active (S : I → Finset J) (A : Finset I) (T : Finset J) :=
  ∀ j ∈ T, ∃ i ∈ A, j ∈ S i

theorem cheapest_part (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I) (n : T.Nonempty) :
    ∃ B ⊆ T, B.Nonempty ∧ Proper D S (rows S A B) B ∧
      (rows S A B).card + capacity D T ≤ (rows S A T).card + capacity D B := by
  let F := T.powerset.filter fun Q => Q.Nonempty
  have t : T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n⟩
  obtain ⟨B,m,h⟩ := exists_min_image F
    (fun W => ((rows S A W).card : ℤ) - capacity D W) ⟨_,t⟩
  have sg := mem_powerset.mp (mem_filter.mp m).1
  refine ⟨B,sg,(mem_filter.mp m).2,?_,by have := h _ t; omega⟩
  intro W w
  have r := inside_rows S (rows S A B) B W
  rw [rows_sub sdiff_subset] at r
  have x := cap_add D w.1
  have q := h (B \ W) (mem_filter.mpr
    ⟨mem_powerset.mpr (sdiff_subset.trans sg),sdiff_nonempty.mpr w.2⟩)
  omega

theorem local_bound (h : Core D S U A) (v : ∀ i, (D i).Nonempty)
    (b : T ⊆ U) (n : T.Nonempty) (a : Active S A T) :
    capacity D T < (rows S A T).card ∧
    ∃ j ∈ T, (uses S A j).card + 2 ≤
      (D j).card + 2*((rows S A T).card - capacity D T) := by
  obtain ⟨B,m,y,p,g⟩ := cheapest_part D S A n
  have c : (rows S A B).Nonempty := by
    obtain ⟨j,l⟩ := y
    obtain ⟨i,u,q⟩ := a j (m l)
    exact ⟨i,row_mem.mpr ⟨u,j,l,q⟩⟩
  have f := projection h (m.trans b) c
  have x := enough p v f
  obtain ⟨j,t,z⟩ := projected_bound p v f y
  rw [uses_sub t] at z
  exact ⟨by omega,j,m t,by omega⟩

theorem tight_digit (h : Core D S U A) (v : ∀ i, (D i).Nonempty)
    (b : T ⊆ U) (n : T.Nonempty) (a : Active S A T)
    (e : (rows S A T).card = capacity D T + 1) :
    ∃ j ∈ T, (uses S A j).card = (D j).card := by
  obtain ⟨j,m,g⟩ := (local_bound h v b n a).2
  have l := (local_bound h v (singleton_subset_iff.mpr (b m)) (singleton_nonempty j)
    (fun i mi => a i (singleton_subset_iff.mpr m mi))).1
  have r : rows S A {j} = uses S A j := by ext; simp [rows,uses]
  rw [r,capacity,sum_singleton] at l
  exact ⟨j,m,by omega⟩


theorem projected_core (h : Core D S U A) (v : ∀ i, (D i).Nonempty)
    (b : T ⊆ U) (n : T.Nonempty) (a : Active S A T)
    (e : (rows S A T).card = capacity D T + 1) :
    Core D S T (rows S A T) := by
  refine ⟨projection h b (card_pos.mp (by omega)),fun B d w => ?_⟩
  have sp : Sparse D S B T := by
    intro W g
    rcases eq_or_ssubset_of_subset g with rfl | m
    · have l := card_lt_card d
      have u : (inside S B W W).card ≤ B.card := card_filter_le _ _
      omega
    · have i : inside S B T W ⊆ inside S (rows S A T) T W :=
        fun _ l => member_inside.mpr ⟨d.1 (member_inside.mp l).1,(member_inside.mp l).2⟩
      have i' := card_le_card i
      have t := inside_rows S (rows S A T) T W
      rw [rows_sub sdiff_subset] at t
      have q := cap_add D m.1
      have l := (local_bound h v (sdiff_subset.trans b) (sdiff_nonempty.mpr m.2)
          (fun j f => a j (mem_sdiff.mp f).1)).1
      omega
  obtain ⟨c,_,r⟩ := w
  obtain ⟨x,g,l⟩ := escape sp v c
  obtain ⟨i,p,q⟩ := r x (fun j _ => g j)
  exact l i p q

end
end Erdos1189.Incidence
