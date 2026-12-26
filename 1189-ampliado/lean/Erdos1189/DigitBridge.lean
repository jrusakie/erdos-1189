import Erdos1189.Peel
/-! Incidence theorems for actual integers, with every reassignment allowed. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {L : ℕ} {A : Finset ℕ}

def labels (L : ℕ) (j : Place L) : Finset ℕ := range j.fst.val

theorem labels_pos (j : Place L) : (labels L j).Nonempty :=
  ⟨0,mem_range.mpr (base_prime j).pos⟩

theorem words_iff (p : L ≠ 0) (h : ∀ i ∈ A, 1 < i) (d : ∀ i ∈ A, i ∣ L) :
    Win (labels L) (support L) univ A ↔ IsCoveringSet A := by
  constructor
  · rintro ⟨a,r,c⟩
    let y (i : ℕ) (j : Place L) : Alphabet j :=
      if e : a i j < j.fst.val then ⟨a i j,e⟩ else ⟨0,(base_prime j).pos⟩
    choose b u using fun i => letters_surjective p (y i)
    refine ⟨h,b,fun z => ?_⟩
    obtain ⟨i,m,g⟩ := c (fun j => (letters L z j).val)
      (fun j _ => mem_range.mpr (letters L z j).isLt)
    refine ⟨i,m,(modEq_iff_words p (d i m) z (b i)).mpr ?_⟩
    rw [u i]
    intro j s
    have e := mem_range.mp (r i m j (mem_univ _) s)
    apply Fin.ext
    simpa only [y,dite_eq_left e] using g j (mem_univ _) s
  · rintro ⟨_,b,u⟩
    refine ⟨fun i j => (letters L (b i) j).val,fun i _ j _ _ =>
      mem_range.mpr (letters L (b i) j).isLt,fun x c => ?_⟩
    let y : Digits L := fun j => ⟨x j,mem_range.mp (c j (mem_univ _))⟩
    obtain ⟨z,s⟩ := letters_surjective p y
    obtain ⟨i,m,g⟩ := u z
    have e := (modEq_iff_words p (d i m) z (b i)).mp g
    rw [s] at e
    exact ⟨i,m,fun j _ l => congrArg Fin.val (e j l)⟩

theorem integer_iff (p : L ≠ 0) (h : ∀ i ∈ A, 1 < i) (d : ∀ i ∈ A, i ∣ L) :
    Core (labels L) (support L) univ A ↔ IsIrreducibleCoveringSet A := by
  unfold Core IsIrreducibleCoveringSet
  refine and_congr (words_iff p h d) ?_
  refine forall_congr' fun B => forall_congr' fun b => not_congr ?_
  exact words_iff p (fun i m => h i (b.1 m)) (fun i m => d i (b.1 m))

theorem active_lcm (h : ∀ i ∈ A, 1 < i) : Active (support (period A)) A univ := by
  intro j _
  obtain ⟨i,t⟩ := active h j
  exact ⟨i,i.2,t⟩

theorem period_cost (L : ℕ) : capacity (labels L) univ = cost L := by
  rw [cost_eq_slots]
  simp [capacity,labels,Alphabet]

theorem integer_peel (h : ∀ i ∈ A, 1 < i)
    (pick : ∀ F : Finset (Place (period A)), F.Nonempty → ↥F) :
    peel (labels (period A)) pick (Fintype.card (Place (period A)))
      (support (period A)) univ A = true ↔
      IsIrreducibleCoveringSet A ∧ A.card = cost (period A) + 1 := by
  rw [peel_step pick labels_pos _ (active_lcm h) card_univ,period_cost,
    integer_iff (period_ne h) h (fun _ m => divides_period m)]

theorem integer_degree (h : IsIrreducibleCoveringSet A)
    {T : Finset (Place (period A))} (n : T.Nonempty) :
    let S := support (period A)
    let w := capacity (labels (period A)) T
    w < (rows S A T).card ∧
    ∃ j ∈ T, (uses S A j).card + 2 ≤ j.fst.val + 2*((rows S A T).card - w) := by
  have t := (integer_iff (period_ne h.1.1) h.1.1 (fun _ m => divides_period m)).mpr h
  have a : Active (support (period A)) A T := fun i _ =>
    active_lcm h.1.1 i (mem_univ _)
  simpa only [labels,card_range] using local_bound t labels_pos (subset_univ T) n a

end
end Erdos1189.Incidence
