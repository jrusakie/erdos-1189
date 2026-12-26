import Erdos1189.Regions

/-! No independent negative catalogue is necessary. A family of short
generators reconstructs all the regions to be checked. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T : Mask} {k x : ℕ} {P F : Collection}

theorem extend_free (v : ∀ i ∈ U, 1 < i) (s : A ⊆ U) (n : ¬blockedBy P A) :
    ∃ B ∈ maxima U P, Leads A B := by
  obtain ⟨B,r,g⟩ := to_rim v (show OpenAt A.card U P A from ⟨s,rfl,n⟩)
  obtain ⟨t,e⟩ := spread_ok (f:=U.card) v r (by omega)
  exact ⟨_,mem_maxima.mpr e,g.trans (sub_leads t)⟩

theorem short_iff (u : U ⊆ Icc 2 x) (r : Represents k x F) (s : D ⊆ U) :
    blockedBy (short k F) D ↔ ∃ A ⊆ D, A.card < k ∧ IsCoveringSet A := by
  constructor
  · rintro ⟨C,c,g⟩
    obtain ⟨w,l⟩ := short_ok r Subset.rfl _ c
    obtain ⟨A,t,e,h⟩ := g.transfer w (pool_good (s.trans u))
    exact ⟨A,t,e.trans_lt l,h⟩
  · rintro ⟨A,t,l,w⟩
    obtain ⟨B,b,g⟩ := r.trim.2 A
      ⟨w,l.le,fun _ m => (mem_Icc.mp (u (s (t m)))).2⟩
    exact ⟨B,mem_filter.mpr ⟨b,g.card.trans_lt l⟩,g.trans (sub_leads t)⟩

theorem edge_iff (u : U ⊆ Icc 2 x) (r : Represents k x F) :
    D ∈ edges k U ↔ D ∈ maxima U (short k F) ∧ k ≤ D.card ∧ Dry k D := by
  rw [edge_mem,mem_maxima]
  constructor
  · rintro ⟨s,c,h,p⟩
    refine ⟨⟨s,?_,fun B b n g => ?_⟩,c,h⟩
    · intro q
      obtain ⟨A,t,l,z⟩ := (short_iff u r s).mp q
      exact h A t l.le z
    · exact Classical.byContradiction fun ne => n ((short_iff u r b).mpr (p _ b g ne))
  · rintro ⟨⟨s,_,q⟩,c,h⟩
    exact ⟨s,c,h,fun B b g ne => (short_iff u r b).mp
      (Classical.byContradiction fun n => ne (q _ b n g))⟩

def blank (k : ℕ) (U : Mask) (P : Collection) : Prop :=
  ∀ D ∈ maxima U P, k ≤ D.card → ¬(batch k D).Nonempty
instance (k U P) : Decidable (blank k U P) := by unfold blank; infer_instance

theorem blank_sound (v : ∀ i ∈ U, 1 < i) (p : Positive k P) (h : blank k U P)
    (s : A ⊆ U) (ir : IsIrreducibleCoveringSet A) (c : A.card = k) : False := by
  obtain ⟨D,m,g⟩ := extend_free v s (p.open_of ir c s).2.2
  have good : ∀ i ∈ D, 1 < i := fun i d => v i ((mem_maxima.mp m).1 d)
  have dry := (batch_empty good).mp (h D m (c.ge.trans g.card))
  exact dry.pass good g c.le ir.1

theorem blank_iff (u : U ⊆ Icc 2 x) (r : Represents k x F) :
    blank k U (short k F) ↔ ¬∃ A ⊆ U, IsIrreducibleCoveringSet A ∧ A.card = k := by
  constructor
  · rintro b ⟨A,s,i,c⟩
    exact blank_sound (pool_good u) (short_ok r Subset.rfl) b s i c
  · intro l D m _ h
    obtain ⟨s,n,_⟩ := mem_maxima.mp m
    have v := pool_good (s.trans u)
    obtain ⟨t,c,w⟩ := batch_mem v (readOne_info h).1
    rcases c.eq_or_lt with q|q
    · exact l ⟨_,t.trans s,readOne_critical v h,q⟩
    exact n ((short_iff u r s).mpr ⟨_,t,q,w⟩)

theorem one_side_aux (u : U ⊆ Icc 2 x) (r : Represents k x F) :
    (¬∃ A ⊆ U, IsIrreducibleCoveringSet A ∧ A.card = k) ↔
      ∃ P, (∀ C ∈ P, IsIrreducibleCoveringSet C ∧ C.card < k) ∧ blank k U P := by
  constructor
  · intro l
    exact ⟨short k F,fun _ m => ⟨r.critical (mem_filter.mp m).1,
      (mem_filter.mp m).2⟩,(blank_iff u r).mpr l⟩
  · rintro ⟨P,p,h⟩ ⟨A,s,ir,c⟩
    exact blank_sound (pool_good u) (P:=P)
      (fun C t => ⟨(p C t).1.1,(p C t).2⟩) h s ir c

theorem one_side (u : U ⊆ Icc 2 x) :
    (¬∃ A ⊆ U, IsIrreducibleCoveringSet A ∧ A.card = k) ↔
      ∃ P, (∀ C ∈ P, IsIrreducibleCoveringSet C ∧ C.card < k) ∧ blank k U P :=
  one_side_aux u (at_top k x)

theorem certificate_minimum (k x : ℕ) :
    IsLeast (largestModulus k) x ↔ x ∈ largestModulus k ∧
      ∃ P, (∀ C ∈ P, IsIrreducibleCoveringSet C ∧ C.card < k) ∧ blank k (pool (x-1)) P := by
  rw [← one_side (U:=pool (x-1)) (k:=k) (filter_subset _ _ : pool (x-1) ⊆ Icc 2 (x-1))]
  rw [dual_minimum,← screen_exact (U:=pool (x-1)) (k:=k) (pool_good
    (filter_subset _ _ : pool (x-1) ⊆ Icc 2 (x-1)))]

theorem edges_bound (u : U ⊆ Icc 2 x) (r : Represents k x F) :
    (edges k U).card ≤ 2 ^ ∑ C ∈ short k F, weight C := by
  have sub : edges k U ⊆ regions U (short k F) :=
    fun _ m => (mem_maxima.mp ((edge_iff u r).mp m).1).in_regions
  exact (card_le_card sub).trans
    (regions_bound (pool_good u) fun _ m => r.critical (mem_filter.mp m).1)

end Erdos1189.Transport
