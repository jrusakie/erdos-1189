import Erdos1189.CutRule
/-! Learn only generators of strictly smaller degree. Stop at the first
degree-k outcome of the separation problem. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

theorem pool_labels (x : ℕ) (i : ℕ) (m : i ∈ pool x) : 1 < i :=
  pool_good (filter_subset _ _ : pool x ⊆ Icc 2 x) _ m

theorem opportunity (p : Positive k P) (m : n ∈ largestModulus k) (t : n ≤ x) :
    ∃ B, OpenDemand k P (pool x) B ∧ height B = n := by
  obtain ⟨B,h,c,l⟩ := m
  have v := pool_mem h (fun i a => (l.2 a).trans t)
  exact ⟨B,⟨⟨v,c.le,h.1⟩,(p.open_of h c v).2.2⟩,(at_height h.1.nonempty).unique l⟩

theorem survey_none (p : Positive k P) (m : ¬(survey k P (pool x)).Nonempty) :
    ∀ n ∈ largestModulus k, x < n := by
  intro n g
  by_contra! h
  obtain ⟨B,l,_⟩ := opportunity p g h
  exact m (survey_live (pool_labels x) l)

theorem survey_first (p : Positive k P) (m : A ∈ survey k P (pool x)) (e : A.card = k) :
    IsIrreducibleCoveringSet A ∧ height A ≤ x ∧ IsLeast (largestModulus k) (height A) := by
  have q := survey_reassign (pool_labels x) m
  obtain ⟨u,b⟩ := survey_spec (pool_labels x) m
  have s : height A ≤ x := height_le fun _ h => (mem_Icc.mp (mem_filter.mp (u.1.1 h)).1).2
  refine ⟨q,s,⟨A,q,e,at_height q.1.nonempty⟩,fun n h => ?_⟩
  rcases le_total n x with t|t
  · obtain ⟨B,v,rfl⟩ := opportunity p h t
    exact (b B v).1
  exact s.trans t

theorem survey_short (r : Represents k x F)
    (m : A ∈ survey k P (pool x)) (e : A.card ≠ k) :
    promote k x A ∈ short k F ∧ promote k x A ∉ P := by
  have h := survey_reassign (pool_labels x) m
  obtain ⟨⟨u,n,w⟩,q⟩ := (survey_spec (pool_labels x) m).1
  have b : Winner k x A := ⟨w,n,fun i t => (mem_Icc.mp (mem_filter.mp (u t)).1).2⟩
  have l : promote k x A ∈ basis F ∧ Leads (promote k x A) A :=
    climb_ok r b (le_refl _)
  have f := same_degree l.2 h (r.critical l.1).1
  exact ⟨mem_filter.mpr ⟨l.1,f.trans_lt (lt_of_le_of_ne n e)⟩,
    fun z => q ⟨_,z,l.2⟩⟩

theorem survey_monotone {Q : Collection} (s : P ⊆ Q)
    (v : ∀ i ∈ D, 1 < i) (m : A ∈ survey k P D) (n : B ∈ survey k Q D) :
    Better A B := by
  obtain ⟨g,f⟩ := (survey_spec v n).1
  exact (survey_spec v m).2 _ ⟨g,by rintro ⟨C,c,l⟩; exact f ⟨C,s c,l⟩⟩

end Erdos1189.Transport.Direct
