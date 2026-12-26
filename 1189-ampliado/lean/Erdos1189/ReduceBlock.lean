import Erdos1189.PackRows
/-! Two directions with arbitrary reassignments after arbitrary deletions. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

theorem pack_win (v : ∀ i, (D i).Nonempty) (g : T ⊆ U)
    (c : Core D S T R) (w : Win D S U B) :
    Win D (collapse S R) (U \ T) (pack R B) := by
  obtain ⟨a,f⟩ := w
  have rep : ∃ y : J → ℕ, (∀ j ∈ U \ T, y j ∈ D j) ∧
      ∀ z, Gap D S U T B R a z → Gap D S U T B R a y := by
    by_cases q : ∃ y, Gap D S U T B R a y
    · obtain ⟨y,h⟩ := q
      exact ⟨y,h.1,fun _ _ => h⟩
    · choose x hx using v
      exact ⟨x,fun j _ => hx j,fun z h => (q ⟨z,h⟩).elim⟩
  obtain ⟨y,r,h⟩ := rep
  let d : Option I → J → ℕ
    | none => y
    | some i => a i
  refine ⟨d,?_,fun z m => ?_⟩
  · rintro (_|i) l j e t
    · exact r _ e
    · exact f.1 i (mem_some.mp l).1 _ (mem_sdiff.mp e).1 t
  · by_cases k : ∃ i ∈ B \ R, Reads S (U \ T) z (a i) i
    · obtain ⟨i,l,q⟩ := k
      exact ⟨some i,mem_some.mpr (mem_sdiff.mp l),q⟩
    push Not at k
    have zf : Gap D S U T B R a z := ⟨m,k⟩
    have gz := lit g c f zf
    have gy := lit g c f (h z zf)
    refine ⟨none,mem_none.mpr (fun i l => (gz i l).1),?_⟩
    intro j e t
    obtain ⟨i,l,r⟩ := mem_biUnion.mp (show j ∈ R.biUnion S from t)
    exact ((gz i l).2 _ e r).trans ((gy i l).2 _ e r).symm

theorem unpack_win (v : ∀ i, (D i).Nonempty) (g : T ⊆ U) (b : B ⊆ A) (eq : R = rows S A T)
    (c : Win D S T R) (w : Win D (collapse S R) (U \ T) (pack R B)) :
    Win D S U B := by
  obtain ⟨a,f⟩ := c
  obtain ⟨y,d⟩ := w
  let z (i : I) (j : J) :=
    if i ∈ R then (if j ∈ T then a i j else y none j) else y (some i) j
  by_cases all : R ⊆ B
  · refine ⟨z,fun i m j u l => ?_,fun x h => ?_⟩
    · by_cases mem : i ∈ R
      · simp only [z,ite_eq_left mem]
        split
        · exact f.1 _ mem _ (by assumption) l
        · exact d.1 none (mem_none.mpr all) _ (mem_sdiff.mpr ⟨u,by assumption⟩)
            (mem_biUnion.mpr ⟨i,mem,l⟩)
      · have t : j ∉ T := fun r => mem (eq.symm ▸ row_mem.mpr ⟨b m,j,r,l⟩)
        simp only [z,ite_eq_right mem]
        exact d.1 _ (mem_some.mpr ⟨m,mem⟩) _ (mem_sdiff.mpr ⟨u,t⟩) l
    · obtain ⟨_|i,m,t⟩ := d.2 x (fun j e => h _ (mem_sdiff.mp e).1)
      · obtain ⟨i,e,p⟩ := f.2 x (fun j l => h _ (g l))
        refine ⟨i,all e,fun j u l => ?_⟩
        simp only [z,ite_eq_left e]
        split
        · exact p j (by assumption) l
        · exact t j (mem_sdiff.mpr ⟨u,by assumption⟩) (mem_biUnion.mpr ⟨i,e,l⟩)
      · obtain ⟨e,n⟩ := mem_some.mp m
        refine ⟨i,e,fun j u l => ?_⟩
        have k : j ∉ T := fun r => n (eq.symm ▸ row_mem.mpr ⟨b e,j,r,l⟩)
        simp only [z,ite_eq_right n]
        exact t j (mem_sdiff.mpr ⟨u,k⟩) l
  · choose u hu using v
    let x (i : I) := if i ∈ R then u else y (some i)
    refine ⟨x,fun i m j f r => ?_,fun q h => ?_⟩
    · by_cases s : i ∈ R
      · simpa only [x,ite_eq_left s] using hu j
      · have k : j ∉ T := fun l => s (eq.symm ▸ row_mem.mpr ⟨b m,j,l,r⟩)
        simp only [x,ite_eq_right s]
        exact d.1 _ (mem_some.mpr ⟨m,s⟩) j (mem_sdiff.mpr ⟨f,k⟩) r
    · obtain ⟨_|i,m,t⟩ := d.2 q (fun j e => h _ (mem_sdiff.mp e).1)
      · exact (all (mem_none.mp m)).elim
      obtain ⟨e,n⟩ := mem_some.mp m
      refine ⟨i,e,fun j l r => ?_⟩
      have k : j ∉ T := fun f => n (eq.symm ▸ row_mem.mpr ⟨b e,j,f,r⟩)
      simp only [x,ite_eq_right n]
      exact t j (mem_sdiff.mpr ⟨l,k⟩) r


theorem compressed (v : ∀ i, (D i).Nonempty) (g : T ⊆ U) (b : B ⊆ A)
    (c : Core D S T (rows S A T)) :
    Win D S U B ↔ Win D (collapse S (rows S A T)) (U \ T) (pack (rows S A T) B) :=
  ⟨pack_win v g c,unpack_win v g b rfl c.1⟩

theorem core_compressed (v : ∀ i, (D i).Nonempty) (g : T ⊆ U) (n : (rows S A T).Nonempty)
    (c : Core D S T (rows S A T)) :
    Core D S U A ↔ Core D (collapse S (rows S A T)) (U \ T) (pack (rows S A T) A) := by
  have r : rows S A T ⊆ A := filter_subset _ _
  constructor
  · intro h
    refine ⟨(compressed v g Subset.rfl c).mp h.1,fun L m w => ?_⟩
    obtain ⟨B,s,rfl⟩ := unpack r n m
    exact h.2 B s ((compressed v g s.1 c).mpr w)
  · intro h
    refine ⟨(compressed v g Subset.rfl c).mpr h.1,fun B m w => ?_⟩
    exact h.2 _ (pack_strict r m) ((compressed v g m.1 c).mp w)

theorem factor_core (v : ∀ i, (D i).Nonempty) (g : T ⊆ U)
    (n : T.Nonempty) (a : Active S A T) (e : (rows S A T).card = capacity D T + 1) :
    Core D S U A ↔ Core D S T (rows S A T) ∧
      Core D (collapse S (rows S A T)) (U \ T) (pack (rows S A T) A) := by
  have r : (rows S A T).Nonempty := card_pos.mp (by omega)
  constructor
  · intro h
    have q := projected_core h v g n a e
    exact ⟨q,(core_compressed v g r q).mp h⟩
  · exact fun h => (core_compressed v g r h.1).mpr h.2

end
end Erdos1189.Incidence
