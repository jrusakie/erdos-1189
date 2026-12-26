import Erdos1189.Simpson
/-! Projected product covers. The strong minimality test lets every row change. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

def inside (S : I → Finset J) (A : Finset I) (U T : Finset J) :=
  A.filter fun i => ∀ j ∈ U, j ∈ S i → j ∈ T

def rows (S : I → Finset J) (A : Finset I) (U : Finset J) :=
  A.filter fun i => ∃ j ∈ U, j ∈ S i

def uses (S : I → Finset J) (A : Finset I) (j : J) :=
  A.filter fun i => j ∈ S i

def capacity (D : J → Finset ℕ) (U : Finset J) := ∑ j ∈ U, ((D j).card - 1)

def Reads (S : I → Finset J) (U : Finset J) (x b : J → ℕ) (i : I) :=
  ∀ j ∈ U, j ∈ S i → x j = b j

def Full (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I)
    (a : I → J → ℕ) :=
  (∀ i ∈ A, ∀ j ∈ U, j ∈ S i → a i j ∈ D j) ∧
  ∀ x : J → ℕ, (∀ j ∈ U, x j ∈ D j) → ∃ i ∈ A, Reads S U x (a i) i

def Win (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I) :=
  ∃ a, Full D S U A a

def Core (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I) :=
  Win D S U A ∧ ∀ B ⊂ A, ¬ Win D S U B

def Sparse (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I) (U : Finset J) :=
  ∀ T ⊆ U, (inside S A U T).card ≤ capacity D T

def Proper (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I) (U : Finset J) :=
  ∀ T ⊂ U, (inside S A U T).card ≤ capacity D T

def Positions (D : J → Finset ℕ) (T : Finset J) : Finset (Σ _ : J, ℕ) :=
  T.sigma fun v => range ((D v).card - 1)

theorem pos_size : (Positions D T).card = capacity D T := by
  simp [Positions,card_sigma,capacity]

theorem positions_match (p : Sparse D S A U) :
    ∃ f : A → (Σ _ : J, ℕ), Function.Injective f ∧
      ∀ i, (f i).1 ∈ U ∧ (f i).1 ∈ S i ∧ (f i).2 < (D (f i).1).card - 1 := by
  let G (i : A) := Positions D (U ∩ S i)
  have cond : ∀ F : Finset ↥A, F.card ≤ (F.biUnion G).card := by
    intro F
    let T := F.biUnion fun i => U ∩ S i
    have t : T ⊆ U := biUnion_subset.mpr fun _ _ => inter_subset_left
    have lim := p T t
    have inc : F.image Subtype.val ⊆ inside S A U T := by
      intro i hi
      obtain ⟨r,m,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨r.2,fun j h n => mem_biUnion.mpr ⟨r,m,mem_inter.mpr ⟨h,n⟩⟩⟩
    have bound := card_le_card inc
    rw [card_image_of_injective _ Subtype.val_injective] at bound
    have sub : Positions D T ⊆ F.biUnion G := by
      intro x hx
      obtain ⟨d,r⟩ := mem_sigma.mp hx
      obtain ⟨i,m,e⟩ := mem_biUnion.mp d
      exact mem_biUnion.mpr ⟨i,m,mem_sigma.mpr ⟨e,r⟩⟩
    exact (bound.trans lim).trans (pos_size.symm.le.trans (card_le_card sub))
  obtain ⟨f,i,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' G).mp cond
  refine ⟨f,i,fun r => ?_⟩
  obtain ⟨d,t⟩ := mem_sigma.mp (m r)
  exact ⟨(mem_inter.mp d).1,(mem_inter.mp d).2,mem_range.mp t⟩

theorem escape (p : Sparse D S A U) (v : ∀ j, (D j).Nonempty) (a : I → J → ℕ) :
    ∃ x : J → ℕ, (∀ j, x j ∈ D j) ∧ ∀ i ∈ A, ¬Reads S U x (a i) i := by
  obtain ⟨f,hf,m⟩ := positions_match p
  have one (j : J) : ∃ t ∈ D j, ∀ i, (f i).1 = j → t ≠ a i j := by
    let H : Finset ↥A := univ.filter fun i => (f i).1 = j
    have le : H.card ≤ (range ((D j).card - 1)).card := by
      refine card_le_card_of_injOn (fun i => (f i).2) ?_ ?_
      · intro i hi
        have h := (mem_filter.mp hi).2
        rw [mem_coe,mem_range,←h]
        exact (m i).2.2
      · intro i hi b hb e
        have s := (mem_filter.mp hi).2.trans (mem_filter.mp hb).2.symm
        apply hf
        change (f i).2 = (f b).2 at e
        exact Sigma.ext s (heq_of_eq e)
    rw [card_range] at le
    have small : (H.image (fun i : A => a i j)).card < (D j).card := by
      have := card_pos.mpr (v j)
      exact card_image_le.trans_lt (by omega)
    obtain ⟨t,g,b⟩ := exists_mem_notMem_of_card_lt_card small
    exact ⟨t,g,fun i e u => b (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,u.symm⟩)⟩
  choose x g b using one
  refine ⟨x,g,fun i mi e => ?_⟩
  let r : A := ⟨i,mi⟩
  exact b _ r rfl (e (f r).1 (m r).1 (m r).2.1)

theorem enough (p : Proper D S A U) (v : ∀ j, (D j).Nonempty)
    (h : Win D S U A) : capacity D U < A.card := by
  by_contra! e
  have g : Sparse D S A U := by
    intro T sub
    rcases eq_or_ssubset_of_subset sub with rfl | d
    · exact (card_filter_le _ _).trans e
    · exact p _ d
  obtain ⟨a,_,f⟩ := h
  obtain ⟨x,l,b⟩ := escape g v a
  obtain ⟨i,m,r⟩ := f x (fun j _ => l j)
  exact b i m r

end
end Erdos1189.Incidence
