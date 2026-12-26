import Erdos1189.Incidence
/-! Projecting away equality cases in the dual Hall inequalities. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

theorem row_mem {i : I} :
    i ∈ rows S A T ↔ i ∈ A ∧ ∃ j ∈ T, j ∈ S i := mem_filter

theorem member_inside {i : I} :
    i ∈ inside S A U T ↔ i ∈ A ∧ ∀ j ∈ U, j ∈ S i → j ∈ T := mem_filter

theorem inside_rows (S : I → Finset J) (A : Finset I) (U T : Finset J) :
    (inside S A U T).card + (rows S A (U \ T)).card = A.card := by
  have e : inside S A U T = A \ rows S A (U \ T) := by
    ext i
    rw [member_inside,mem_sdiff,row_mem]
    simp only [mem_sdiff]
    grind
  rw [e]
  exact card_sdiff_add_card_eq_card (show rows S A (U \ T) ⊆ A from filter_subset _ _)

theorem cap_add (D : J → Finset ℕ) (g : T ⊆ U) :
    capacity D (U \ T) + capacity D T = capacity D U := sum_sdiff g

theorem rows_sub {A : Finset I} {S : I → Finset J} (g : T ⊆ U) :
    rows S (rows S A U) T = rows S A T := by
  ext i
  simp only [row_mem]
  grind

theorem uses_sub {A : Finset I} {S : I → Finset J} (m : j ∈ U) :
    uses S (rows S A U) j = uses S A j := by
  ext i
  simp only [uses,mem_filter,row_mem]
  grind

theorem restrict (w : Win D S U A) (sub : T ⊆ U) (v : ∀ j, (D j).Nonempty)
    (l : Sparse D S (inside S A U T) T) :
    Win D S (U \ T) (rows S A (U \ T)) := by
  obtain ⟨a,r,c⟩ := w
  obtain ⟨y,d,b⟩ := escape l v a
  refine ⟨a,fun i m j g => r i (row_mem.mp m).1 j (mem_sdiff.mp g).1,fun x h => ?_⟩
  let z := fun j => if j ∈ T then y j else x j
  have q : ∀ j ∈ U, z j ∈ D j := by
    intro j e
    unfold z
    split
    · exact d _
    · rename_i n; exact h j (mem_sdiff.mpr ⟨e,n⟩)
  obtain ⟨i,m,e⟩ := c z q
  refine ⟨i,row_mem.mpr ⟨m,?_⟩,fun j g k => ?_⟩
  · by_contra! no
    apply b i (member_inside.mpr ⟨m,?_⟩)
    · intro j f u
      simpa only [z,ite_eq_left f] using e j (sub f) u
    · intro j f u
      exact by_contradiction fun n => no j (mem_sdiff.mpr ⟨f,n⟩) u
  · obtain ⟨l,n⟩ := mem_sdiff.mp g
    simpa only [z,ite_eq_right n] using e j l k

theorem sparse_piece (p : Proper D S A U) (g : T ⊂ U) :
    Sparse D S (inside S A U T) T := by
  intro W w
  have b : inside S (inside S A U T) T W ⊆ inside S A U W := by
    intro i m
    obtain ⟨m,t⟩ := member_inside.mp m
    obtain ⟨m,s⟩ := member_inside.mp m
    exact member_inside.mpr ⟨m,fun j h r => t j (s _ h r) r⟩
  exact (card_le_card b).trans (p W (Finset.ssubset_of_subset_of_ssubset w g))

theorem tight_piece (p : Proper D S A U) (g : T ⊂ U)
    (t : (inside S A U T).card = capacity D T) :
    Proper D S (rows S A (U \ T)) (U \ T) := by
  intro W w
  have b : T ∪ W ⊂ U := by
    refine ⟨union_subset g.1 (w.1.trans sdiff_subset),fun e => w.2 ?_⟩
    exact fun j m => (mem_union.mp (e (mem_sdiff.mp m).1)).resolve_left (mem_sdiff.mp m).2
  have z := p _ b
  have r := inside_rows S A U (T ∪ W)
  have f := inside_rows S (rows S A (U \ T)) (U \ T) W
  rw [rows_sub sdiff_subset,sdiff_sdiff_left] at f
  change _ + (rows S A (U \ (T ∪ W))).card = _ at f
  have s := inside_rows S A U T
  have u : capacity D (T ∪ W) = capacity D T + capacity D W := by
    exact sum_union (disjoint_left.mpr fun _ m l => (mem_sdiff.mp (w.1 l)).2 m)
  rw [u] at z
  omega

end
end Erdos1189.Incidence
