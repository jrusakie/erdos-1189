import Erdos1189.DeficitPrice
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R H : Finset I} {j : J} {s : ℕ}
    {P Q : Finset (Option I)}

/-! Indicator for the original labelled rows when several contracted
sites have equal tags. After deletion the deficit is optimized anew. -/

theorem extend_win (v : ∀ i, (D i).Nonempty) (b : B ⊆ A) (t : Win D S U B) :
    Win D S U A := by
  obtain ⟨a,h,f⟩ := t
  choose z m using v
  refine ⟨fun i => if i ∈ B then a i else z,?_,?_⟩
  · intro i _ j q l
    by_cases e : i ∈ B
    · simpa [e] using h i e j q l
    simpa [e] using m j
  intro x r
  obtain ⟨i,e,c⟩ := f x r
  exact ⟨i,b e,by simpa only [ite_eq_left e] using c⟩

theorem core_erase (v : ∀ i, (D i).Nonempty) :
    Core D S U A ↔ Win D S U A ∧ ∀ i ∈ A, ¬ Win D S U (A.erase i) := by
  refine ⟨fun h => ⟨h.1,fun i m => h.2 _ (erase_ssubset m)⟩,fun h => ⟨h.1,?_⟩⟩
  intro B l t
  obtain ⟨i,m,e⟩ := exists_of_ssubset l
  exact h.2 i m (extend_win v (subset_erase.mpr ⟨l.1,e⟩) t)

theorem copies_core (v : ∀ i, (D i).Nonempty) (w : W ⊆ U)
    (l : Disjoint A R) (p : ∀ i ∈ R, S i ∩ U = W) :
    Core D S U (A ∪ R) ↔ deficit D S U W A = R.card ∧
      ∀ i ∈ A, R.card < deficit D S U W (A.erase i) := by
  have ea (i : I) (m : i ∈ A) :
      ¬ Win D S U ((A ∪ R).erase i) ↔ R.card < deficit D S U W (A.erase i) := by
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp l m),
      with_copies v w (l.mono_left (erase_subset i A)) p,not_le]
  have er (i : I) (m : i ∈ R) :
      ¬ Win D S U ((A ∪ R).erase i) ↔ R.card - 1 < deficit D S U W A := by
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp l.symm m),
      with_copies v w (l.mono_right (erase_subset i R)) (fun j b => p j (mem_of_mem_erase b)),
      card_erase_of_mem m,not_le]
  rw [core_erase v,with_copies v w l p]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨?_,fun i m => (ea i m).mp (g i (mem_union_left R m))⟩
    rcases R.eq_empty_or_nonempty with z|⟨i,m⟩
    · simpa [z] using h
    have := (er i m).mp (g i (mem_union_right A m))
    omega
  rintro ⟨e,g⟩
  refine ⟨e.le,?_⟩
  intro i m
  rcases mem_union.mp m with t|t
  · exact (ea i t).mpr (g i t)
  exact (er i t).mpr (by have := card_pos.mpr (show R.Nonempty from ⟨i,t⟩); omega)

end
end Erdos1189.Incidence
