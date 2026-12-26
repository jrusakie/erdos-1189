import Erdos1189.GapCount
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! The same two matrices measure the complete distribution. -/

def mass (k x : ℕ) := census (Profile.core k x) k (max k (x-2))

noncomputable def boxSet (k x : ℕ) :=
  (((Profile.core k x).powersetCard k).filter IsIrreducibleCoveringSet)

theorem measured (k x : ℕ) : mass k x = (boxSet k x).card := by
  apply exact_count (fun i z => proper k x i (Profile.contained k x z)) _ (le_max_left _ _)
  intro i z
  have t := (mem_Icc.mp (mem_filter.mp (Profile.contained k x z)).1).2
  omega

theorem mem_boxSet :
    S ∈ boxSet k x ↔ IsIrreducibleCoveringSet S ∧ S.card = k ∧ ∀ i ∈ S, i ≤ x := by
  rw [boxSet,mem_filter,mem_powersetCard]
  refine ⟨fun h => ⟨h.2,h.1.2,?_⟩,fun h => ⟨⟨Profile.kept h.1 h.2.1.le h.2.2,h.2.1⟩,h.1⟩⟩
  exact fun _ z => (mem_Icc.mp (mem_filter.mp (Profile.contained k x (h.1.1 z))).1).2

theorem possible : 0 < mass k x ↔ ∃ n ∈ largestModulus k, n ≤ x := by
  rw [measured,card_pos]
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨i,c,u⟩ := mem_boxSet.mp h
    have e := isGreatest_max' S i.1.nonempty
    exact ⟨_,⟨S,i,c,e⟩,u _ e.1⟩
  rintro ⟨_,⟨S,i,c,e⟩,b⟩
  exact ⟨S,mem_boxSet.mpr ⟨i,c,fun _ z => (e.2 z).trans b⟩⟩

theorem through (k x : ℕ) : mass k x < mass k (x+1) ↔ x+1 ∈ largestModulus k := by
  have s : boxSet k x ⊆ boxSet k (x+1) := by
    intro S h
    obtain ⟨i,c,u⟩ := mem_boxSet.mp h
    exact mem_boxSet.mpr ⟨i,c,fun a z => (u a z).trans (Nat.le_succ _)⟩
  rw [measured,measured]
  constructor
  · intro l
    have p : boxSet k x ⊂ boxSet k (x+1) := ⟨s,fun v => l.not_ge (card_le_card v)⟩
    obtain ⟨S,h,b⟩ := (ssubset_iff_of_subset s).mp p
    obtain ⟨i,c,u⟩ := mem_boxSet.mp h
    have f : x+1 ∈ S := by
      by_contra v
      exact b (mem_boxSet.mpr ⟨i,c,fun a j => Nat.lt_succ_iff.mp
        ((u a j).lt_of_ne (fun e => v (e ▸ j)))⟩)
    exact ⟨S,i,c,f,fun _ z => u _ z⟩
  rintro ⟨S,i,c,f⟩
  apply card_lt_card
  refine ⟨s,fun t => ?_⟩
  have b := t (mem_boxSet.mpr ⟨i,c,fun _ z => f.2 z⟩)
  exact (Nat.not_succ_le_self x) ((mem_boxSet.mp b).2.2 _ f.1)

theorem all (k : ℕ) : mass k (3 * 2^(k-3)) = irreducibleCount k := by
  have e : (boxSet k (3 * 2^(k-3)) : Set Mask) =
      {S | IsIrreducibleCoveringSet S ∧ S.card = k} := by
    ext S
    refine mem_boxSet.trans ?_
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    rintro ⟨i,c⟩
    have h := (admissible_size k).mp ⟨S,i,c⟩
    have t := isGreatest_max' S i.1.nonempty
    have a := (sharp_maximum k h).2 (show S.max' _ ∈ largestModulus k from ⟨S,i,c,t⟩)
    exact ⟨i,c,fun _ z => (t.2 z).trans a⟩
  exact (measured ..).trans ((Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard e))

end Erdos1189.RankGap
