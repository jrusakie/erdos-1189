import Erdos1189.DeficitWords
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R H : Finset I} {j : J} {s : ℕ}
    {P Q : Finset (Option I)}

/-! Each member of a repeated projected type can pay for exactly
one missing projection. Other labels may be completely arbitrary. -/

variable {a : I → J → ℕ} {Y : Finset (J → ℕ)}

theorem seats (v : ∀ i, (D i).Nonempty) (q : ∀ y ∈ Y, valid D W y)
    (b : Y.card ≤ R.card) :
    ∃ t : I → J → ℕ, (∀ i, valid D W (t i)) ∧ ∀ y ∈ Y, ∃ i ∈ R, t i = y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥Y ≤ Fintype.card ↥R by simpa)
  choose z m using v
  let t (i : I) := if h : ∃ y : ↥Y, (f y).val = i then h.choose.val else z
  refine ⟨t,fun i => ?_,fun y e => ⟨_,(f ⟨y,e⟩).2,?_⟩⟩
  · unfold t
    split
    · exact q _ (Subtype.property _)
    exact fun j _ => m j
  let l : ↥Y := ⟨y,e⟩
  have h : ∃ u : ↥Y, (f u).val = (f l).val := ⟨l,rfl⟩
  change t (f l).val = l.val
  rw [show t (f l).val = h.choose.val by simp only [t,dite_eq_left h]]
  exact congrArg Subtype.val (f.injective (Subtype.ext h.choose_spec))

theorem enough_slots (v : ∀ i, (D i).Nonempty) (w : W ⊆ U) (l : Disjoint A R)
    (p : ∀ i ∈ R, S i ∩ U = W) (g : legalMarks D S U A a)
    (b : (blanks D S U W A a).card ≤ R.card) : Win D S U (A ∪ R) := by
  have q (y) (e : y ∈ blanks D S U W A a) : valid D W y := by
    obtain ⟨x,h,_,rfl⟩ := (missed_iff w).mp e
    intro j m
    simpa [projectTo,m] using h _ (w m)
  obtain ⟨t,z,r⟩ := seats v q b
  let c i := if i ∈ R then t i else a i
  have e (i) (m : i ∈ A) : c i = a i := ite_eq_right (disjoint_left.mp l m)
  refine ⟨c,fun i m j d y => ?_,fun x h => ?_⟩
  · rcases mem_union.mp m with u|u
    · rw [e _ u]
      exact g _ u j d y
    simpa [c,u] using z i j (show j ∈ W by rw [←p _ u]; exact mem_inter.mpr ⟨y,d⟩)
  by_cases f : misses S U A a x
  · obtain ⟨i,m,b⟩ := r _ ((missed_iff w).mpr ⟨x,h,f,rfl⟩)
    refine ⟨i,mem_union_right _ m,(projected_read (p _ m)).mpr ?_⟩
    ext j
    by_cases t : j ∈ W <;> simp [projectTo,c,m,b,t]
  unfold misses at f
  push Not at f
  obtain ⟨i,m,j⟩ := f
  exact ⟨i,mem_union_left _ m,by rwa [e _ m]⟩

theorem seats_needed (w : W ⊆ U) (p : ∀ i ∈ R, S i ∩ U = W)
    (g : Full D S U (A ∪ R) a) : (blanks D S U W A a).card ≤ R.card := by
  refine (card_le_card (t:=R.image (fun i => projectTo W (a i))) ?_).trans card_image_le
  intro y t
  obtain ⟨x,h,f,rfl⟩ := (missed_iff w).mp t
  obtain ⟨i,u,m⟩ := g.2 _ h
  have k := (mem_union.mp u).resolve_left (fun e => f i e m)
  exact mem_image.mpr ⟨_,k,((projected_read (p i k)).mp m).symm⟩

end
end Erdos1189.Incidence
