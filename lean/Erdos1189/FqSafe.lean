import Erdos1189.FmCount
import Erdos1189.FnPairs

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

/-! Successive construction of a center assignment with no error
mask. A conflict at a doubled label is forbidden as soon as both
labels are present. No work on its descendants is required. -/

variable {k d : ℕ} {S D : Mask} {c b : Piece → ℕ} {a f : Grid.Choice} {ds : List ℕ}

theorem separated_restrict (g : separated D a) (s : S ⊆ D) (v : ∀ i ∈ S, f i = a i) :
    separated S f := by
  intro i h p u
  rw [v _ u,v _ h]
  exact g i (s h) p (s u)

def guarded (k : ℕ) (c : Piece → ℕ) :
    List ℕ → Mask → Grid.Choice → (Piece → ℕ) → Finset Grid.Choice
  | [],S,a,_ => if separated S a then {a} else ∅
  | d::ds,S,a,b =>
    if separated S a then
      (Fm.available k c b d).biUnion fun r =>
        guarded k c ds (insert d S) (Function.update a d r) (Fm.rest k c b d r)
    else ∅

theorem mem_guarded (nd : ds.Nodup) (dj : Disjoint S ds.toFinset) :
    f ∈ guarded k c ds S a b ↔
      separated (S ∪ ds.toFinset) f ∧ Fm.Valid k ds.toFinset c b f ∧
        ∀ i ∉ ds.toFinset, f i = a i := by
  induction ds generalizing S a b with
  | nil =>
    simp only [guarded,List.toFinset_nil,union_empty,notMem_empty,not_false_eq_true,
      forall_true_left]
    constructor
    · split
      · intro w
        obtain rfl := mem_singleton.mp w
        exact ⟨by assumption,by simp [Fm.Valid,Regular,Fm.spent,block],fun _ => rfl⟩
      · simp
    · rintro ⟨h,_,v⟩
      obtain rfl := funext v
      simp [h]
  | cons d ds ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at dj ⊢
    have e : d ∉ ds.toFinset := by simpa using ne
    have s : Disjoint (insert d S) ds.toFinset := by
      rw [disjoint_insert_left]
      exact ⟨e,Disjoint.mono_right (subset_insert _ _) dj⟩
    rw [guarded,Fm.valid_insert e,union_insert,←insert_union]
    constructor
    · intro m
      split at m
      · obtain ⟨r,h,u⟩ := mem_biUnion.mp m
        obtain ⟨p,v,y⟩ := (ih nd s).mp u
        have z : f d = r := (y _ e).trans (Function.update_self ..)
        subst r
        refine ⟨p,⟨h,v⟩,fun i t => ?_⟩
        have a : i ≠ d ∧ i ∉ ds.toFinset := by simpa using t
        exact (y i a.2).trans (Function.update_of_ne a.1 ..)
      · simp at m
    · rintro ⟨p,⟨h,v⟩,y⟩
      have g : separated S a :=
        separated_restrict p (Subset.trans (subset_insert _ _) subset_union_left)
          (fun i t => (y i (disjoint_left.mp dj t)).symm)
      rw [ite_eq_left g]
      refine mem_biUnion.mpr ⟨f d,h,(ih nd s).mpr ⟨p,v,fun i z => ?_⟩⟩
      by_cases eq : i = d
      · subst i
        rw [Function.update_self]
      rw [Function.update_of_ne eq]
      exact y i (by simp [eq,z])

def safeMarks (k : ℕ) (D : Mask) (c : Piece → ℕ) :=
  guarded k c (D.sort (· ≤ ·)) ∅ (fun _ => 0) (fun _ => 2 * (threshold k - 1))

theorem mem_safeMarks :
    a ∈ safeMarks k D c ↔ separated D a ∧ a ∈ valMarks k D c := by
  rw [safeMarks,mem_guarded (sort_nodup D (· ≤ ·)) (by simp),sort_toFinset,empty_union,mem_valMarks]

end
end Erdos1189.Fixed
